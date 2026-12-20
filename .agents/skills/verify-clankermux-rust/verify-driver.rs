mod plain;
mod stream;
mod vt;
mod session {
    pub use crate::plain::decision::{Body, Session, Shared};
}
mod registry {
    pub use crate::plain::decision::Fail;
}

fn notify(s: &session::Session, notified: tokio::sync::futures::OwnedNotified) {
    use std::task::{Context, Waker};
    s.wake.notify_waiters();
    let mut context = Context::from_waker(Waker::noop());
    assert!(std::pin::pin!(notified).poll(&mut context).is_ready());
}

mod original {
    include!("wait.rs");

    type Decision = Result<Result<Box<Waited>, Option<Instant>>, Fail>;

    pub(crate) fn check(
        s: &Session,
        until: Until,
        started: Instant,
        deadline: Option<Instant>,
        tick: u64,
    ) -> Result<(Option<String>, Decision), Fail> {
        let mut w = Waiter::new(
            Facts::new(until)?,
            StreamCursor {
                offset: 1,
                marker: 0,
            },
        );
        w.started = started;
        w.status_since = tick;
        let regex = match &w.facts.output {
            Some(Needle::Regex(re)) => Some(re.as_str().to_owned()),
            _ => None,
        };
        let decision = match w.fallback(s, deadline) {
            Ok(Check::Fired(result)) => Ok(Ok(result)),
            Ok(Check::Pending {
                notified,
                recheck_at,
            }) => {
                crate::notify(s, notified);
                Ok(Err(recheck_at))
            }
            Err(e) => Err(e),
        };
        Ok((regex, decision))
    }
}

fn main() {
    plain::decision::verify();
}
