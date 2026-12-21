def replace(source, old, new):
    if source.count(old) != 1:
        raise SystemExit(f"Review shutdown or parking observation at {old!r}")
    return source.replace(old, new)


identity = """
struct Arc;
impl Arc {
    fn ptr_eq(current: &u64, session: &u64) -> bool { *current == *session }
}
"""


def project(method, stopping, clean):
    locked = """    async fn park_if(self: &Arc<Self>, session: &Shared, changed: bool) {
        let park_lock = session.lock().unwrap().park_lock.clone();
        let _one_at_a_time = park_lock.lock().await;
"""
    if not method.startswith(locked):
        raise SystemExit("Review park_if lock and session")
    body = replace(method[len(locked):], "self.is_stopping()", stopping)
    body = replace(body, "s.unparked.is_none()", clean)
    branch = "        let removed = {\n"
    body = replace(body, branch + "            let s = session.lock().unwrap();\n", branch)
    before, inner = body.split(branch)
    dirty, _ = inner.split("            s.removed.then(")
    prefix = (before + dirty).replace("return;", "return false;")
    body = replace(body, "s.removed", "marked")
    body = replace(body, "s.id.clone()", "key.clone()")
    body = replace(body, "self\n                .get(&id)", "lookup(&id)")
    body = replace(body, "self.park_locked(session).await;", "Some(*session)")
    return prefix.rstrip(), body.replace("return;", "return None;").rstrip()
