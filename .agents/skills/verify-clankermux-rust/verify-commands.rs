include!("shell.rs");

mod original {
    use crate::ghostty_vt;
    include!("commands.rs");
}

fn main() {
    use PromptKind::*;
    use SemanticPrompt::*;

    let marks = [
        PromptStart(Primary),
        PromptStart(Secondary),
        PromptStart(Right),
        PromptStart(Continuation),
        InputStart,
        OutputStart,
        CommandEnd,
    ];
    let mut cases = vec![Vec::new()];
    for output in [None, Some(2)] {
        for end in [None, Some(4)] {
            for exit in [None, Some(-1)] {
                let c = Command {
                    start: 1,
                    output,
                    end,
                    exit,
                };
                cases.push(vec![c]);
                cases.push(vec![Command { start: 0, ..c }, c]);
            }
        }
    }
    for initial in cases {
        for limit in 0..=3 {
            for mark in marks {
                for exit in [None, Some(i32::MIN), Some(i32::MAX)] {
                    let mut original = original::Commands::load(initial.clone());
                    let mut lifted = Commands::load(initial.clone());
                    assert_eq!(
                        original.apply(mark, exit, u64::MAX, limit),
                        lifted.apply(mark, exit, u64::MAX, limit)
                    );
                    assert_eq!(original.all(), lifted.all());
                    assert_eq!(original.current(), lifted.current());
                }
            }
        }
    }
}
