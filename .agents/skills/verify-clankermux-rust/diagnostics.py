import json
from pathlib import Path
import re
import sys

iterator = "core::iter::traits::iterator::Iterator"
double_ended = "core::iter::traits::double_ended::DoubleEndedIterator"
deque = "alloc::collections::vec_deque::iter::Iter"
slice_iter = "core::slice::iter::Iter"
overflowing = {"forward_overflowing", "backward_overflowing"}
reviewed = {
    "KeyScan": [
        ("key_scan::scan", "position", slice_iter, "TraitImpl"),
        ("key_scan::Shell::split", "collect", "alloc::vec::drain::Drain", "TraitDefault"),
    ],
    "Outer": [
        ("outer::Expect::expects_string", "any", deque, "TraitDefault"),
        ("outer::Expect::filter", "any", deque, "TraitDefault"),
        ("outer::_::filter::_::call_once", "position", deque, "TraitDefault"),
    ],
    "Direct": [
        ("direct::payload", "map", slice_iter, "TraitDefault"),
        ("direct::payload", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "Recovery": [
        ("startup::load", "flatten", "std::fs::ReadDir", "TraitDefault"),
        ("startup::load", "map", "core::iter::adapters::flatten::Flatten", "TraitDefault"),
        ("startup::pick", "rev", slice_iter, "TraitDefault"),
    ],
    "Persist": [("persist::write", "flatten", "persist::os::ReadDir", "TraitDefault")],
    "Sealed": [
        ("sealed::Session::apply_report", "any", slice_iter, "TraitImpl"),
        ("sealed::Session::ack", "map", slice_iter, "TraitDefault"),
        ("sealed::Session::ack", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "Status": [
        ("statuscheck::Records::resolved", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
        ("statuscheck::Records::attention", "filter_map", "alloc::collections::btree::map::Values", "TraitDefault"),
        ("statuscheck::Records::attention", "min_by_key", "core::iter::adapters::filter_map::FilterMap", "TraitDefault"),
        ("statuscheck::Records::all", "map", "alloc::collections::btree::map::Values", "TraitDefault"),
        ("statuscheck::Records::all", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
        ("statuscheck::Records::all", "map", "alloc::vec::into_iter::IntoIter", "TraitDefault"),
        ("statuscheck::Records::all", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
        ("statuscheck::Session::apply_status_report", "collect", "core::option::IntoIter", "TraitDefault"),
        ("statuscheck::Records::evict", "min_by_key", "alloc::collections::btree::map::Iter", "TraitDefault"),
        ("statuscheck::Records::drop_transient", "filter", "alloc::collections::btree::map::Values", "TraitDefault"),
        ("statuscheck::Records::drop_transient", "map", "core::iter::adapters::filter::Filter", "TraitDefault"),
        ("statuscheck::Records::drop_transient", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
        ("statuscheck::Session::ack", "map", slice_iter, "TraitDefault"),
        ("statuscheck::Session::ack", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
        ("statuscheck::Records::resolved_since", "filter", "alloc::collections::btree::map::Values", "TraitDefault"),
        ("statuscheck::Records::resolved_since", "map", "core::iter::adapters::filter::Filter", "TraitDefault"),
        ("statuscheck::Records::beneath", "filter", "alloc::collections::btree::map::Keys", "TraitDefault"),
        ("statuscheck::Records::beneath", "map", "core::iter::adapters::filter::Filter", "TraitDefault"),
        ("statuscheck::Records::beneath", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "Charges": [
        ("readtext::json_len", "map", "core::str::iter::Bytes", "TraitDefault"),
        ("readtext::json_len", "sum", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "Gate": [
        ("gate::Connection::permits", "any", "std::collections::hash::map::Values", "TraitDefault"),
    ],
    "AttachmentEndModel": [
        ("closing::Session::attachments_finished", "all", slice_iter, "TraitImpl"),
        ("closing::session::printable", "map", "core::str::iter::Chars", "TraitDefault"),
        ("closing::session::printable", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "B64": [
        ("base64::encode::add_padding", "next", "core::ops::range::Range", "TraitImpl"),
    ],
    "History": [
        ("entry::history::Commands::current", "rfind", deque, "TraitDefault"),
    ],
    "Recent": [
        ("recent::get", "position", deque, "TraitDefault"),
        ("recent::insert", "map", deque, "TraitDefault"),
        ("recent::insert", "sum", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "Packet": [
        ("proto::frame::owned_parts", "map", slice_iter, "TraitDefault"),
        ("proto::frame::owned_parts", "sum", "core::iter::adapters::map::Map", "TraitDefault"),
    ],
    "OptimizedWire": [
        ("proto::frame::FrameType::from_u8", "find", "core::iter::adapters::copied::Copied", "TraitDefault"),
    ],
    "Model": [
        ("entry::plain::decision::Waiter::fallback", "find", deque, "TraitDefault"),
        ("entry::plain::decision::Records::resolved_since", "filter", "alloc::collections::btree::map::Values", "TraitDefault"),
        ("entry::plain::decision::Records::resolved_since", "map", "core::iter::adapters::filter::Filter", "TraitDefault"),
        *[("entry::plain::decision::_::fallback::_::call", "flatten", "core::array::iter::IntoIter", "TraitDefault"),
          ("entry::plain::decision::_::fallback::_::call", "min", "core::iter::adapters::flatten::Flatten", "TraitDefault")] * 4,
        ("entry::history::Commands::current", "find", "core::iter::adapters::rev::Rev", "TraitImpl"),
        ("entry::history::Commands::current", "rev", deque, "TraitDefault"),
        ("entry::journal::publication::pieces", "filter", "core::ops::range::Range", "TraitDefault"),
        ("entry::journal::publication::pieces", "map", "core::iter::adapters::filter::Filter", "TraitDefault"),
        ("entry::journal::publication::pieces", "filter", "core::iter::adapters::map::Map", "TraitDefault"),
        ("entry::journal::publication::pieces", "chain", "core::iter::adapters::filter::Filter", "TraitDefault"),
        ("entry::journal::publication::resume", "map", "alloc::vec::into_iter::IntoIter", "TraitDefault"),
        ("entry::journal::publication::hold", "take_while", slice_iter, "TraitDefault"),
        ("entry::journal::publication::hold", "count", "core::iter::adapters::take_while::TakeWhile", "TraitDefault"),
        ("entry::pages::Session::to_proto", "map", slice_iter, "TraitDefault"),
        ("entry::pages::Session::to_proto", "collect", "core::iter::adapters::map::Map", "TraitDefault"),
        ("entry::roots", "peekable", deque, "TraitDefault"),
        ("entry::Task::fresh", "peekable", deque, "TraitDefault"),
        ("entry::journal::replay_events", "filter", deque, "TraitDefault"),
        ("entry::size::Session::smallest", "filter_map", slice_iter, "TraitDefault"),
        ("entry::size::Session::smallest", "fold", "core::iter::adapters::filter_map::FilterMap", "TraitImpl"),
        ("entry::size::Session::decide", "any", slice_iter, "TraitImpl"),
        ("entry::size::Session::eligible", "any", slice_iter, "TraitImpl"),
        ("entry::size::Session::report_action", "any", slice_iter, "TraitImpl"),
        ("entry::size::Session::apply_report", "any", slice_iter, "TraitImpl"),
        ("entry::vt::prefix_len", "fold", slice_iter, "TraitImpl"),
    ],
}


def trait(method):
    if method in overflowing:
        return "core::iter::range::Step"
    return double_ended if method == "rfind" else iterator


def warning(method):
    return (f"[Warn ] When retrieving the builtin information for trait decl '{trait(method)}', "
            f"could not find the information for item '{method}'. The model defined in the Lean "
            "library seems to be missing the corresponding field.")


def fields(node, key):
    if isinstance(node, dict):
        if key in node:
            yield node[key]
        node = node.values()
    elif not isinstance(node, list):
        return
    for child in node:
        yield from fields(child, key)


def name(item):
    return "::".join(part.get("Ident", ["_"])[0] for part in item["item_meta"]["name"])


def dispatches(crate, methods):
    types = {v[0]: v[1]["Adt"] for v in fields(crate, "Value")
             if isinstance(v, list) and len(v) == 2 and isinstance(v[1], dict) and "Adt" in v[1]}

    traits = {v[0]: v[1] for v in fields(crate, "Value")
              if isinstance(v, list) and len(v) == 2 and isinstance(v[1], dict) and "trait_decl_ref" in v[1]}

    def receiver(ty):
        adt = types[ty["Deduplicated"]] if "Deduplicated" in ty else ty["Value"][1]["Adt"]
        return name(crate["type_decls"][adt["id"]])

    def dispatch(regular, callee, method, kind):
        target = regular["kind"]["Fun"]
        source = callee["src"][kind]
        trait_id = source["trait_ref"]["id"]
        decl = crate["trait_decls"][trait_id]
        slot = source["item_id"]
        item = decl["methods"][slot]["skip_binder"]
        if name(decl) != trait(method) or item["name"] != method or callee["def_id"] != target:
            raise SystemExit(f"Review trait for {name(callee)}")
        if kind == "TraitDefault":
            if name(callee) != trait(method) + "::" + method or item["default"]["id"] != target:
                raise SystemExit(f"Review default for {name(callee)}")
            ty = receiver(regular["generics"]["types"][0])
            if (model == "Model" and method == "filter_map") or (model == "Packet" and method == "map"):
                return ty
            binding = regular["generics"]["trait_refs"][0]["skip_binder"]
            ref = traits[binding["Deduplicated"]] if "Deduplicated" in binding else binding["Value"][1]
            if ref["trait_decl_ref"]["id"] != trait_id:
                raise SystemExit(f"Review receiver for {name(callee)}")
            impl_id = ref["kind"]["TraitImpl"]["id"]
        else:
            impl_id = source["impl_ref"]["id"]
        impl = crate["trait_impls"][impl_id]
        implemented = impl["impl_trait"]
        if implemented["id"] != trait_id or impl["methods"][slot]["skip_binder"]["id"] != target:
            raise SystemExit(f"Review implementation for {name(callee)}")
        actual = receiver(implemented["generics"]["types"][0])
        if kind == "TraitDefault" and actual != ty:
            raise SystemExit(f"Review receiver for {name(callee)}")
        return actual

    for caller in filter(None, crate["fun_decls"]):
        for call in fields(caller["body"], "Call"):
            regular = call["call"]["func"].get("Regular", {})
            target = regular.get("kind", {}).get("Fun")
            if target is None:
                continue
            callee = crate["fun_decls"][target]
            method = name(callee).split("::")[-1]
            if method not in methods or not isinstance(callee["src"], dict):
                continue
            kind, = callee["src"]
            if kind not in ("TraitDefault", "TraitImpl"):
                continue
            if method == "min" and name(callee) == "core::cmp::impls::_::min":
                continue
            owner = name(caller)
            if "InherentImpl" in caller["src"]:
                owner = receiver(caller["src"]["InherentImpl"]["self_ty"]) + "::" + owner.split("::")[-1]
            yield owner, method, dispatch(regular, callee, method, kind), kind


def check_direct(crate):
    sites = {
        "direct::_::parse": "direct::payload::_::call_mut",
        "direct::_::decode": "direct::payload",
        "direct::_::new": "direct::prepare",
        "direct::_::mode": "direct::prepare",
        "direct::_::encode": "direct::prepare",
        "direct::encode_paste": "direct::prepare",
    }
    functions = crate["fun_decls"]
    seen = []
    for caller in filter(None, functions):
        for call in fields(caller["body"], "Call"):
            target = call["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")
            if target is not None and (callee := name(functions[target])) in sites:
                seen.append((callee, name(caller)))
    if sorted(seen) != sorted(sites.items()):
        raise SystemExit(f"Review send codec call sites: {seen}")


def check_writer(twin, expected):
    source = "proto::frame::encode_parts"
    owned = "proto::frame::owned_parts"
    original = json.loads(Path("Borrowed.llbc").read_text())
    if Path("Borrowed.charon").read_text() or original["has_errors"]:
        raise SystemExit("Review borrowed encoder extraction")
    borrowed = original["translated"]
    calls = sorted(dispatches(borrowed, {"map", "sum"}))
    if calls != sorted((source, *row[1:]) for row in expected):
        raise SystemExit(f"Review borrowed encoder iterator dispatch: {calls}")

    def targets(crate, caller):
        functions = crate["fun_decls"]
        body, = [f["body"] for f in functions if f and name(f) == caller]
        return [name(functions[call["call"]["func"]["Regular"]["kind"]["Fun"]])
                for call in fields(body, "Call")]

    wrapper = json.loads(Path("Wrapper.llbc").read_text())["translated"]
    slice_call = "core::array::_::as_slice"
    if (targets(wrapper, "proto::frame::encode_frame") != [slice_call, source] or
            targets(wrapper, "proto::frame::encode_output_frame") != [
                "core::num::_::to_le_bytes", slice_call, slice_call, source]):
        raise SystemExit("Review encode_parts caller dispatch")
    raw = targets(borrowed, source)
    copy = targets(twin, owned)
    if raw[-1] != "alloc::vec::_::extend_from_slice" or copy != raw[:-1] + ["alloc::vec::_::deref", raw[-1]]:
        raise SystemExit(f"Review borrowed and owned writer calls: {raw} vs {copy}")
    if (targets(borrowed, source + "::_::call_mut") != ["core::slice::_::len"] or
            targets(twin, owned + "::_::call_mut") != ["alloc::vec::_::len"]):
        raise SystemExit("Review part length dispatch")


model, = sys.argv[1:]
charon = Path(model + ".charon").read_text()
if charon:
    raise SystemExit(f"Review {model}.charon: {charon}")

expected = reviewed.get(model, [])
methods = {method for _, method, _, _ in expected}
warnings = overflowing if model == "B64" else methods
if model == "Model":
    warnings = methods | overflowing
log = re.sub(r"\x1b\[[0-9;]*m", "", Path(model + ".log").read_text())
messages = [line for line in log.splitlines()
            if line and not line.startswith(("[Info ] ", "Source: ", "Compiler source: "))]
if sorted(messages) != sorted(map(warning, warnings)):
    raise SystemExit(f"Review {model}.log: expected {sorted(warnings)}, got {messages}")
if expected:
    llbc = json.loads(Path(model + ".llbc").read_text())
    if llbc["charon_version"] != "0.1.322" or llbc["has_errors"]:
        raise SystemExit(f"Review Charon extraction: {model}.llbc")
    try:
        actual = sorted(dispatches(llbc["translated"], methods | warnings))
    except (KeyError, TypeError, IndexError, ValueError) as error:
        raise SystemExit(f"Review {model}.llbc: unexpected dispatch structure ({error})") from error
    if model == "Direct":
        check_direct(llbc["translated"])
    if model == "Packet":
        check_writer(llbc["translated"], expected)
    if actual != sorted(expected):
        raise SystemExit(f"Review {model}.llbc: expected {expected}, got {actual}")
    if model == "B64" and Path("B64/Funs.lean").read_text().count(
            "core.iter.range.IteratorRange.next core.iter.range.StepUsize") != 1:
        raise SystemExit("Review B64 range.next and its Step instance")
    for method in sorted(warnings):
        print(f"{model} warning: missing {trait(method)}::{method} field")
    for owner, item, ty, kind in actual:
        print(f"  {owner} → {ty}::{item} ({kind})")
