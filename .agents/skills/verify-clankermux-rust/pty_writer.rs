pub struct Writer {
    steps: Vec<Step>,
    writes: Vec<Vec<u8>>,
}
pub enum Step {
    Refused,
    Closed,
    Stall,
    Failed,
    Written(usize),
}
pub struct Guard<'a> {
    step: Step,
    writes: &'a mut Vec<Vec<u8>>,
}
pub struct Readiness(bool);
pub struct Fd<'a> {
    step: &'a Step,
    writes: &'a mut Vec<Vec<u8>>,
}
pub struct Key;
pub struct Completion {
    pub key: Key,
    calls: usize,
    open: bool,
}
fn drop(permit: &mut usize) {
    *permit += 1;
}
impl Completion {
    fn send(&mut self, _: ()) -> Result<(), ()> {
        self.calls += 1;
        if self.open { Ok(()) } else { Err(()) }
    }
}
impl Writer {
    fn writable(&mut self) -> Result<Guard<'_>, ()> {
        match self.steps.pop().unwrap() {
            Step::Refused => Err(()),
            step => Ok(Guard {
                step,
                writes: &mut self.writes,
            }),
        }
    }
}
impl Guard<'_> {
    fn ready(&self) -> Readiness {
        Readiness(matches!(self.step, Step::Closed))
    }
    fn try_io<F: FnOnce(Fd<'_>) -> Result<usize, ()>>(
        &mut self,
        f: F,
    ) -> Result<Result<usize, ()>, ()> {
        let rc = f(Fd {
            step: &self.step,
            writes: self.writes,
        });
        if matches!(self.step, Step::Stall) {
            Err(())
        } else {
            Ok(rc)
        }
    }
}
impl Readiness {
    fn is_write_closed(&self) -> bool {
        self.0
    }
}
impl Fd<'_> {
    fn get_ref(self) -> Self {
        self
    }
}
pub mod rustix {
    pub mod io {
        pub fn write(fd: crate::Fd<'_>, bytes: &[u8]) -> Result<usize, ()> {
            fd.writes.push(bytes.to_vec());
            match fd.step {
                crate::Step::Written(n) => Ok(*n),
                _ => Err(()),
            }
        }
    }
}
pub fn write_input(
    master: &mut Writer,
    bytes: Vec<u8>,
    permit: &mut usize,
    done: Option<&mut Completion>,
) {
    include!("write_turn.rs")
}
