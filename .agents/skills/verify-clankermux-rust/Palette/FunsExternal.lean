module
public import Palette.Types
public import Query.Funs
public import Log.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace palette

def color : ColorKind → query.ColorKind
  | .Foreground => .Foreground
  | .Background => .Background
  | .Cursor => .Cursor

def tone : ColorScheme → query.ColorScheme
  | .Light => .Light
  | .Dark => .Dark

def fromTone : query.ColorScheme → ColorScheme
  | .Light => .Light
  | .Dark => .Dark

def Effects.project (e : Effects) : query.Effects := {e.keep.1 with bg := e.bg, scheme := e.scheme.map tone}

def Effects.scheme_answer (e : Effects) : Result (Option ColorScheme) := do
  let s ← e.project.scheme_answer e.keep.2
  ok (s.map fromTone)

def Terminal.set_color (t : Terminal) (k : ColorKind) (v : Option Rgb) : Result (Apply × Terminal) := do
  let d := t.driver
  let r := d.sets d.applied.length (color k) v
  ok (r,{t with driver := {d with applied := d.applied ++ [(color k,v,r)]}})

def Terminal.mode (t : Terminal) (n : Std.U16) := ok (t.driver.read n)

def parse_rgb (s : Str) (parse : Parse) := ok (parse s)
def default_color (k : ColorKind) := query.default_color (color k)

def color_scheme_report (s : ColorScheme) (o : Seen) := do
  let c := o.channels
  let v ← query.color_scheme_report (tone s) c.encoder
  ok (v,{o with channels := {c with encoded := c.encoded ++ [(tone s,v)]}})

def Live.push_input (l : Live) (v : alloc.vec.Vec Std.U8) (d : Option Done) (o : Seen) := do
  let (r,next) ← query.Live.push_input ⟨l.term.effects.project,l.port⟩ v d ⟨o.channels.sent,o.dropped⟩
  ok (r,{o with channels := {o.channels with sent := next.calls}, dropped := next.dropped})

abbrev core.option.Option.as_deref {T U : Type} := @logcheck.core.option.Option.as_deref T U
abbrev Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize} :=
  @entry.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter T N
abbrev core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize} :=
  @entry.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next T N
