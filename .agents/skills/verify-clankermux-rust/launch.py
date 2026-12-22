from hashlib import sha256
from pathlib import Path

import slots

ranges = []
registry, runner, lib, pty, session = [
    Path(name + ".rs").read_bytes().decode()
    for name in ("registry", "runner", "server-lib", "server-pty", "session")
]


def section(source, start, stop, after=""):
    if after:
        _, source = source.split(after)
    _, body = source.split(start, 1)
    piece = start + body[:body.index(stop)]
    ranges.append(piece)
    return piece


def replace(body, old, new):
    before, after = body.split(old)
    return before + new + after


check = section(registry, "fn check_command(", "\n}")
check = replace(check, "argv.iter().map(", "bytes(argv, |s| ")
check = replace(check, ").sum::<usize>()", "(s))")
check = replace(check, "argv\n            .iter()\n            .map(String::as_str)\n"
                       "            .chain([cwd])\n            .any(", "strings(argv, cwd, ")
check = replace(check, "env\n            .into_iter()\n            .flatten()\n            .any(", "pairs(env, ")
for name in ("s","k","v"):
    check = replace(check, name + ".contains(", "contains(" + name + ", ")
prepare = section(registry, "        let admission = self.launches.token();", "\n    }")
prepare = replace(prepare, "let admission = self.launches.token();", "let admission = ();")
prepare = replace(prepare, "self.is_stopping()", "self.stopping")
prepare = replace(prepare, "self.config.home.to_string_lossy().into_owned()", "self.config.home.clone()")
prepare = replace(prepare, "std::env::var_os(name)", "lookup(&self.inherited, name)")
prepare = replace(prepare, "env.retain(", "retain(&mut env, ")
prepare = replace(prepare, "uuid::Uuid::new_v4().to_string()", "self.id.clone()")
terminal = section(registry, "        let Launch {", "        let term = new_terminal(")
terminal = replace(terminal, "self.config.socket.to_string_lossy().into_owned()", "socket")
fallback = section(lib, "    let shell = if shell.is_empty()", "    Config {")
fallback = replace(fallback, 'std::env::var("SHELL")', 'shell_var')
fallback = replace(fallback, 'std::env::var_os("HOME")', 'home_var')
spawn = section(registry, "fn spawn_error(", "\n}")
spawn = replace(spawn, "e: io::Error", "kind: io::ErrorKind, e: io::Error")
spawn = replace(spawn, "match e.kind()", "match kind")
route = section(runner, "let (output, child) = ", "\n        };").split(" = ", 1)[1]
terminal_spawn = section(registry, "        let term = new_terminal(", "        let pid = child.id()")
terminal_spawn = replace(terminal_spawn, "let term = new_terminal(cols, rows, limits, &self.config.version)",
                         '(if engine { Ok(()) } else { io::Result::Err(io::ErrorKind::Other.into()) })')
terminal_spawn = replace(terminal_spawn, "let (pty, child) = pty::spawn(&argv, std::path::Path::new(&cwd), &env, cols, rows)",
                         "spawn_result(failure)")
dispatch = replace(route, "let (terminal, child) = self.terminal(launch, proto::CreateParams::default())?;\n"
                          "            (Output::Terminal(terminal), child)",
                   "let argv = &launch.argv;\n" + terminal_spawn)
dispatch = replace(dispatch, "let (reader, child) = pty::spawn_plain(&launch.argv, launch.cwd.as_ref(), &launch.env)",
                   "spawn_result(failure)")
dispatch = replace(dispatch, "\n            (Output::Pipe(reader), child)", "")
dispatch = replace(dispatch, "p.interactive", "interactive")
for args in ("&argv", "&launch.argv"):
    dispatch = replace(dispatch, f"spawn_error({args}, e)", f"spawn_error({args}, e.0, e.1)")
route = replace(route, "let (terminal, child) = self.terminal(", "let terminal = (")
route = replace(route, ")?;\n            (Output::Terminal(terminal), child)", ");\n            Output::Terminal(terminal)")
route = replace(route, "let (reader, child) = pty::spawn_plain(", "let reader = pipe(")
route = replace(route, ")\n                .map_err(|e| spawn_error(&launch.argv, e))?;\n            (Output::Pipe(reader), child)",
                ");\n            Output::Pipe(reader)")
run = section(runner, "        let dir = self\n            .config\n            .log_dir", "        let id = launch",
              "pub(crate) fn run(")
create = section(registry, "        let (launch, _admission) =", "        let log = self")
screen = slots.screen(section(runner, "        let (screen, initial) = match &output", "        self.insert_entry("))
screen = replace(screen, "term.session.lock().unwrap().managed", "managed")
login_defaults = section(lib, "        log_dir: ", "        version: env!")
passwd = section(lib, "    let (shell, home) = passwd_entry()", "\n")
passwd = replace(passwd, "passwd_entry()", "passwd")
program = section(pty, "    let (program, arguments) = argv", "    let mut command = Command::new")
program = replace(program, 'io::Error::other("empty argv")', "()")
started = section(runner, "        let id = launch.id.clone();", "        let (output, child)")
started = replace(started, "log.path().to_string_lossy().into_owned()", "log.path()")
create_log = section(registry, "        let log = self", "        let (terminal, child) = self.terminal(launch, params)?;", "pub fn create(")
create_log = replace(create_log, "self\n            .config\n            .log_dir\n            .as_deref()", "directory")
source = ("""
use std::collections::BTreeMap;
use std::{io, path::PathBuf};
use proto::{ErrorCode, Limits, Size, OnExit, SizePolicy, RunParams};
type Fail = (ErrorCode, String);
type Env = BTreeMap<String,String>;
""" + section(registry, "pub fn internal(", "\n}") + """
}
type Pipe = (Vec<String>, Vec<u8>, Env);
fn pipe(_: &[String], _: &str, _: &Env) -> Pipe { unreachable!() }
enum Output { Terminal((Launch, proto::CreateParams)), Pipe(Pipe) }
fn route(p: RunParams, launch: Launch) -> Output {
""" + route + """
}
}

fn lookup(_: &Env,_:&String) -> Option<String> { unreachable!() }
fn contains(_: &str, _: char) -> bool { unreachable!() }
fn bytes(_: &[String], _: impl Fn(&String)->usize) -> usize { unreachable!() }
fn strings(_: &[String],_:&str,_:impl Fn(&str)->bool) -> bool { unreachable!() }
fn pairs(_: Option<&Env>,_:impl Fn((&String,&String))->bool) -> bool { unreachable!() }
fn retain(_: &mut Env,_:impl FnMut(&String,&String)->bool) { unreachable!() }
struct Config { home: String, shell: Vec<String>, limits: Limits, preserve_env: bool, log_dir: Option<String> }
struct Registry { config: Config, stopping: bool, inherited: Env, id: String }
""" + section(registry,"struct Launch {","\n}") + "\n}\n" + check + "\n}\n" +
section(session,"pub fn check_size(","\n}") + "\n}\n" + spawn + """
}
fn spawn_result(failure: Option<io::ErrorKind>) -> Result<((), ()), (io::ErrorKind, io::Error)> {
    match failure {
        Some(kind) => Err((kind, kind.into())),
        None => Ok(((), ())),
    }
}
fn spawn(launch: &Launch, interactive: bool, engine: bool, failure: Option<io::ErrorKind>) -> Result<(), Fail> {
""" + dispatch + """
    }
    Ok(())
}
impl Registry {
    fn prepare(&self, argv: Option<Vec<String>>, cwd: Option<String>, env: Option<Env>)
        -> Result<(Launch, ()), Fail> {
""" + prepare + """
    }
    fn run(&self, p: RunParams) -> Result<(Launch, bool, &str), Fail> {
""" + run + """
        Ok((launch,p.interactive,dir))
    }
    fn create(&self, mut params: proto::CreateParams) -> Result<(Launch, proto::CreateParams), Fail> {
""" + create + """
        Ok((launch,params))
    }
}
fn terminal(launch: Launch, options: proto::CreateParams, limits: &Limits, socket: String)
 -> Result<(String,u16,u16,Env,Vec<String>,String,OnExit,SizePolicy),Fail> {
""" + terminal + """
Ok((label,cols,rows,env,argv,cwd,""" +
section(registry,"options.on_exit.unwrap_or",",") + "," +
section(registry,"options.size_policy.unwrap_or",",") + """))
}
struct Login { log_dir: Option<String>, preserve_env: bool, shell: Vec<String>, home: PathBuf }
fn login(passwd: Option<(String,String)>, shell_var: Result<String,()>, home_var: Option<String>) -> Login {
""" + passwd + """
    let (shell,home) = fallback(shell,home,shell_var,home_var);
    Login {
""" + login_defaults + """
    }
}
fn program(argv: &[String]) -> Result<(&String,&[String]),()> {
""" + program + """
    Ok((program,arguments))
}
fn fallback(shell:String,home:String,shell_var:Result<String,()>,home_var:Option<String>)->(String,PathBuf) {
""" + fallback + """
(shell,home)
}
mod runner {
type Shared = u64;
struct Terminal { session: Shared }
enum Output { Terminal(Terminal), Pipe(()) }
fn screen(output: Output, mut managed: bool) -> (Option<Shared>, bool) {
""" + screen + """
    (screen, managed)
}
}
mod tempfile {
    pub struct NamedTempFile;
    impl NamedTempFile {
        pub fn path(&self) -> String { unreachable!() }
    }
}
struct File;
fn keep_log(_: tempfile::NamedTempFile) -> File { unreachable!() }
fn kept_or_none(log: Option<tempfile::NamedTempFile>) -> Option<File> {
""" + section(registry,"        let log = log.map(keep_log);","\n") + """
    log
}
mod log {
    pub struct Directory;
    pub fn create(_: &Directory, _: &str) -> std::io::Result<super::tempfile::NamedTempFile> { unreachable!() }
}
fn may_log(launch: &Launch, directory: Option<&log::Directory>) -> Result<Option<tempfile::NamedTempFile>, Fail> {
""" + create_log + """
    Ok(log)
}
fn started(launch: &Launch, dir: &log::Directory, interactive: bool, engine: bool,
           failure: Option<io::ErrorKind>) -> Result<(proto::Started, File), Fail> {
    use proto::Started;
""" + started + """
        spawn(launch, interactive, engine, failure)?;
""" + section(runner,"        let log = keep_log(", "\n") +
replace(section(runner,"        Ok(started)", "\n"), "Ok(started)", "Ok((started, log))") + """
}
struct Session { managed: bool }
fn blank() -> Session {
   Session {
""" + section(session,"            managed: ", "\n") + """
   }
}
fn park(s: Session, eligible: &mut bool) {
""" + section(registry, "            let changed = s.unparked.take().is_some();", "            if let Some(parked)").split(";",1)[1] + """
   *eligible = true;
}
mod rustix {
    pub mod termios {
        pub struct Winsize { pub ws_row:u16, pub ws_col:u16, pub ws_xpixel:u16, pub ws_ypixel:u16 }
    }
}
fn size(cols:u16,rows:u16) -> rustix::termios::Winsize {
""" + section(pty, "    let size = rustix::termios::Winsize {", "    Ok(rustix::termios::tcsetwinsize") + """
    size
}
mod descriptors {
    use std::{io, io::PipeWriter, os::fd::OwnedFd, process::Stdio};
    pub struct Command { input: Option<Stdio>, out: Option<Stdio>, err: Option<Stdio>, kill: bool }
    impl Command {
        fn stdin(&mut self,_:Stdio) -> &mut Self { unreachable!() }
        fn stdout(&mut self,_:impl Into<Stdio>) -> &mut Self { unreachable!() }
        fn stderr(&mut self,_:impl Into<Stdio>) -> &mut Self { unreachable!() }
        fn kill_on_drop(&mut self,_:bool) -> &mut Self { unreachable!() }
    }
    pub fn plain(mut command: Command, writer: PipeWriter) -> io::Result<Command> {
""" + section(pty,"    let child = command\n        .stdin", "\n        .spawn()").replace("let child = ", "") + """;
        Ok(command)
    }
    pub fn terminal(mut command: Command, slave: OwnedFd) -> io::Result<Command> {
""" + section(pty,"    command\n        .stdin(Stdio::from", "\n    // After fork") + """
        Ok(command)
    }
}
""")
context = "\0".join((registry, runner, lib, pty, session))
for selected in ranges:
    context = replace(context, selected, "")
digest = sha256(context.encode()).hexdigest()
if digest != "7a21af0d777a8f349be860a3669399930194d8b0449e96209fc801ae5e00a86e":
    raise SystemExit("Review launch context, admission and PTY effects: " + digest)
Path("launch.rs").write_text(source)
