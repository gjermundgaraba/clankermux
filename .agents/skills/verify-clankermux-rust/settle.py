from pathlib import Path
import re

source = Path("connection.rs").read_bytes().decode()


def get(pattern):
    part, = re.findall(pattern, source, re.S | re.M)
    return part


def replace(source, before, after):
    prefix, suffix = source.split(before)
    return prefix + after + suffix


convert = get(r"^impl From<ErrorMessage> for Error \{.*?^}\n")
reply = get(r"^pub struct Reply \{.*?^}\n")
reply = replace(reply, "oneshot::Receiver<Result<Value, ErrorMessage>>", "Receiver")
request = get(r"^    pub async fn request<T: Serialize>.*?^    }\n")
request = replace(request, "pub async fn request<T: Serialize>(&self, method: &str, params: T)",
                  "fn request(&mut self, method: &str, params: Object)")
request = replace(request, "self.finish(reply).await", "self.finish(reply)")
finish = get(r"^    pub async fn finish\(.*?^    }\n")
finish = replace(finish, "pub async fn finish(&self,", "fn finish(&mut self,")
finish = replace(finish, "reply.rx.await", "self.awaited(reply.rx)")
call = get(r"^    pub async fn call<T: Serialize, R: DeserializeOwned>.*?^    }\n")
call = replace(call, "pub async fn call<T: Serialize, R: DeserializeOwned>(", "fn call(")
call = replace(call, "&self,", "&mut self,")
call = replace(call, "params: T,", "params: Object,")
call = replace(call, "Result<R, Error>", "Result<Typed, Error>")
call = replace(call, "self.request(method, params).await?", "self.request(method, params)?")
call = replace(call, "serde_json::from_value(value)", "self.typed(value)")
call = replace(call, 'Error::Protocol(format!("{method} reply: {e}"))', "Error::Protocol(method.into(), e)")
code = """
struct ErrorMessage;
struct Receiver;
struct Object;
struct Initial;
struct Connection;
struct Value;
struct Typed;
enum Error { Server(ErrorMessage), Closed, Ended(usize), Initial(Initial), Protocol(String, usize) }
""" + convert + reply + """
impl Connection {
    fn begin(&mut self, _: &str, _: Object) -> Result<Reply, Error> { unreachable!() }
    fn awaited(&mut self, _: Receiver) -> Result<Result<Value,ErrorMessage>,()> { unreachable!() }
    fn ended(&mut self) -> Option<Error> { unreachable!() }
    fn typed(&mut self, _: Value) -> Result<Typed,usize> { unreachable!() }
""" + request + finish + call + "}\n"
Path("settle.rs").write_text(re.sub(r"\bError\b", "ReceiptError", code))
