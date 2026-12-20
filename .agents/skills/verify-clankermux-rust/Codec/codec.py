from hashlib import sha256
from pathlib import Path
import re


def source(name, digest):
    data = Path(name).read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("review codec input " + name)
    return data.decode()


source("proto/message.rs", "bd2ce6b968eca6cd477fbe8417adec30889bed54d0ca0e4e359c487720774d62")
source("proto/catalog.rs", "865cf2911a37935d4235facbdc4ef9c613da412496830c5132ef5fe1e2328759")
value = source("serde_json-src/value/de.rs", "ceda1bf415aafde89caa83bf275811b70d393717d4e1038e0c61822d2da02993")
number = source("serde_json-src/number.rs", "5cf1e7e46001fd46860c906d9c353d950632af742cbb7c154049ca22d3925073")
impls = source("serde_core-src/de/impls.rs", "ca01083563011d4653f9d63702df8a31289ca4815dcfcfccdfd88ea6b6f78618")
traits = source("serde_core-src/de/mod.rs", "d5c18faaa78e1f0feab1ed43ca4a0fc8fcdc6c28ea4fd4b18fb0f89d165281f6")


def one(pattern, text):
    found, = re.finditer(pattern, text, re.M | re.S)
    return found


def change(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)


def block(text, pattern):
    head = one(r"^( *)" + pattern + r"[^{]*\{", text)
    end = re.search(r"^" + head[1] + r"\}", text[head.end():], re.M)
    if not end:
        raise ValueError(pattern)
    return text[head.start():head.end() + end.end()].strip()


def body(text, pattern):
    return block(text, pattern).split("{", 1)[1][:-1].strip()


def compact(text):
    return re.sub(r"\s+", " ", text)


expanded = Path("expanded.rs").read_text()
derives = block(expanded, "pub mod catalog ") + "\n" + block(expanded, "mod message ")
if sha256(derives.encode()).hexdigest() != "35c27ad30795f01e50d902d7e86b864bf73ec4be0d7efdc5a01b01dd47eb7a31":
    raise ValueError("review codec input expanded.rs: catalog or message")


def data_type(name):
    if name == "Empty":
        return one(r"^    pub struct Empty \{\}$", derives)[0].strip()
    item = block(derives, r"pub (?:enum|struct) " + name + r"\b")
    item = re.sub(r"^ +(?:///|#\[serde|#\[schemars).*\n", "", item, flags=re.M)
    return item.replace("Reply<T = Value>", "Reply<T>")


def numeric(ty, cross):
    other = "u64" if ty == "i64" else "i64"
    which = one(r"^    " + ty + r", NonZero\w+, deserialize_" + ty + r"\n(.*?)^\}", impls)[1]
    one(r"num_self!\(" + ty + ":visit_" + ty, which)
    one(cross + r"!\(.*" + other + ":visit_" + other, which)
    one(r"^    deserialize_number!\(deserialize_" + ty + r"\);", value)
    arms = []
    for inp, macro in ((ty, "num_self"), (other, cross)):
        code = body(block(impls, "macro_rules! " + macro + " ").split("(nonzero")[0], r"fn \$visit<E>\(self, v: \$ty\)").replace("Self::Value", ty)
        code = re.sub(r"Error::invalid_value\(Unexpected::(?:Unsigned|Signed)\(v as [iu]64\), &self\)", "Failure::Invalid", code)
        arms.append(f"fn visit_{inp}(v: {inp}) -> Result<{ty}, Failure> {{ {code} }}")
    float_body = body(traits, r"fn visit_f64<E>\(self, v: f64\)")
    float_body = change(float_body, "Error::invalid_type(Unexpected::Float(v), &self)", "Failure::Invalid")
    arms.append(f"fn visit_f64(_v: f64) -> Result<{ty}, Failure> {{ {float_body} }}")
    any_body = body(block(number, "macro_rules! deserialize_any ").split('#[cfg(feature = "arbitrary_precision")]')[0], r"fn deserialize_any<V>\(self, visitor: V\) -> Result<V::Value, Error>\n        where\n")
    any_body = any_body.replace("self.n", "n.n").replace("visitor.", "")
    decode = body(block(value, "macro_rules! deserialize_number ").split('#[cfg(feature = "arbitrary_precision")]')[0], r"fn \$method<V>")
    decode = change(decode, "n.deserialize_any(visitor)", "number(n)")
    return f"""
mod read_{ty} {{
    use super::*;
    {" ".join(arms)}
    fn number(n: Number) -> Result<{ty}, Failure> {{ {any_body} }}
    impl Member for {ty} {{
        fn decode(input: Value) -> Result<{ty}, Failure> {{ {invalid(decode)} }}
    }}
}}
"""


def invalid(text):
    return change(change(text, "match self {", "match input {"), "self.invalid_type(&visitor)", "Failure::Invalid")


def primitive():
    owned = block(value, r"impl<'de> serde::Deserializer<'de> for Value ")
    string = invalid(body(owned, r"fn deserialize_string<V>"))
    string = change(string, '#[cfg(any(feature = "std", feature = "alloc"))]', "")
    string = change(string, "visitor.visit_string(v)", body(block(impls, r"impl<'de> Visitor<'de> for StringVisitor "), "fn visit_string<E>"))
    option = body(owned, r"fn deserialize_option<V>").replace("match self {", "match deserializer {").replace("visitor.visit_none()", body(impls, "fn visit_none<E>"))
    option = change(option, "visitor.visit_some(self)", change(body(impls, "fn visit_some<D>"), "T::deserialize", "T::decode"))
    return f"""
{block(number, "pub struct Number ")}
{block(number, "enum N ")}
enum Value {{ Null, Number(Number), String(String), Other }}
enum Failure {{ Unknown, Duplicate, Missing, Invalid }}
trait Member: Sized {{ fn decode(input: Value) -> Result<Self, Failure>; }}
impl Member for String {{
    fn decode(input: Value) -> Result<Self, Failure> {{ {string} }}
}}
impl<T: Member> Member for Option<T> {{
    fn decode(deserializer: Value) -> Result<Self, Failure> {{ {option} }}
}}
{numeric("i64", "uint_to_self")}
{numeric("u64", "int_to_uint")}
"""


access = block(value, r"impl<'de> MapAccess<'de> for MapDeserializer ")
key = compact(body(access, "fn next_key_seed<T>"))
key = change(key, "let key_de = MapKeyDeserializer { key: Cow::Owned(key), }; seed.deserialize(key_de).map(Some)", "visit_str(&key).map(Some)")
key = change(key, "self.iter.next()", "step(&mut map.iter)").replace("self.value", "map.value")
item = body(access, "fn next_value_seed<T>")
item = change(item, "seed.deserialize(value)", "T::decode(value)")
item = change(item, 'serde::de::Error::custom("value is missing")', "Failure::Invalid")
reader = f"""
struct Iter<T>(Vec<T>);
fn step<T>(_: &mut Iter<T>) -> Option<T> {{ unreachable!() }}
fn unknown(_: &str) -> Failure {{ Failure::Unknown }}
fn duplicate(_: &str) -> Failure {{ Failure::Duplicate }}
fn missing<T>(_: &str) -> Result<T,Failure> {{ Err(Failure::Missing) }}
{change(block(value, "struct MapDeserializer "), "<Map<String, Value> as IntoIterator>::IntoIter", "Iter<(String, Value)>")}
impl MapDeserializer {{
    fn next_value<T: Member>(&mut self) -> Result<T, Failure> {{ {item} }}
}}
"""


def visitor(name):
    desc = block(derives, r"impl<'de> _serde::Deserialize<'de> for " + name + r"\b")
    field = one(r"enum __Field \{[^}]+\}", desc)[0]
    string = compact(body(desc, r"fn visit_str<__E>"))
    string = change(string, "_serde::de::Error::unknown_field(__value, FIELDS)", "unknown(__value)")
    visit = compact(body(desc, r"fn visit_map<__A>"))
    visit = change(visit, "_serde::de::MapAccess::next_key::<__Field>", "next_key")
    visit = visit.replace("_serde::de::MapAccess::next_value::", "MapDeserializer::next_value::")
    visit = visit.replace("<__A::Error as _serde::de::Error>::duplicate_field", "duplicate")
    visit = visit.replace("_serde::__private230::de::missing_field", "missing")
    module = f"""
mod {name.removesuffix("Params").lower()} {{
    use super::*;
    {field}
    fn visit_str(__value: &str) -> Result<__Field, Failure> {{ {string} }}
    fn next_key(map: &mut MapDeserializer) -> Result<Option<__Field>, Failure> {{ {key} }}
    pub fn read(mut __map: MapDeserializer) -> Result<{name}, Failure> {{ {visit} }}
}}
"""
    return module.replace("_serde::__private230::", "").replace("__Field", "Field").replace("__field", "field")


readers = (
    "CancelParams", "DescribeParams", "TailParams", "RecordParams",
    "SessionParams", "ListParams", "SignalParams", "LabelParams", "SubscribeParams", "DetachParams", "FollowParams",
)
parts = [primitive(), reader, *map(data_type, readers), *map(visitor, readers)]


def writer(name):
    if name == "Reply":
        pattern = r"impl<T> _serde::Serialize for Reply<T> where T: _serde::Serialize"
        head = "impl<T: Encode> Encode for Reply<T>"
    else:
        pattern = r"impl _serde::Serialize for " + name + r"\b"
        head = "impl Encode for " + name
    code = body(block(derives, pattern), r"fn serialize<__S>")
    for path in ("_serde::Serializer::", "_serde::ser::SerializeStruct::"):
        code = code.replace(path, "")
    return f"""
{head} {{
    fn serialize(&self, __serializer: Target) -> Result<Encoded, Failure> {{
        {code}
    }}
}}
"""


emitter = """
struct Target;
struct Encoded;
struct Writer;
trait Encode {
    fn serialize(&self, target: Target) -> Result<Encoded, Failure>;
}
mod sink {
    use super::*;
    pub fn serialize_struct(_: Target, _: &str, _: usize) -> Result<Writer, Failure> { unreachable!() }
    pub fn serialize_field<T: Encode>(_: &mut Writer, _: &str, _: &T) -> Result<(), Failure> { unreachable!() }
    pub fn skip_field(_: &mut Writer, _: &str) -> Result<(), Failure> { unreachable!() }
    pub fn end(_: Writer) -> Result<Encoded, Failure> { unreachable!() }
    pub fn serialize_unit_variant(_: Target, _: &str, _: u32, _: &str) -> Result<Encoded, Failure> { unreachable!() }
    macro_rules! scalar {
        ($t:ty) => {
            impl Encode for $t {
                fn serialize(&self, _: Target) -> Result<Encoded, Failure> { unreachable!() }
            }
        }
    }
    scalar!(bool);
    scalar!(i64);
    scalar!(u64);
    scalar!(String);
    impl<T: Encode> Encode for Option<T> {
        fn serialize(&self, _: Target) -> Result<Encoded, Failure> { unreachable!() }
    }
}
use sink::*;
fn pair(reply: &Reply<Cancelled>, target: Target) -> Result<Encoded, Failure> {
    reply.serialize(target)
}
"""

writers = ("CancelParams", "DescribeParams", "Reply", "Cancelled", "ErrorMessage", "ErrorCode", "Empty", "Started", "Tail")
parts.extend(map(data_type, writers[2:]))
parts.append(emitter)
parts.extend(map(writer, writers))
projection = re.sub(r'(?<!")\bErrorCode\b', "WireErrorCode", "\n".join(parts))
Path("selected.rs").write_text(projection)
