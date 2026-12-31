import FmStage
import FmSeed

/-! Symbolic references to a previously computed level. Their validity
uses only the supplied numerical pattern, not a postulated circuit. -/
namespace FanIn.Mixed
open FanIn.Tail

structure Layer where
  z : Nat
  eps : Nat
  r : Nat
  k : Nat
  blocks : List Block

def Layer.modulus (g : Nat) (l : Layer) := multiplier g l.r l.blocks
def Layer.R (g : Nat) (l : Layer) := residual l.z (l.modulus g) l.eps
def Layer.incoming (g : Nat) (l : Layer) := l.z/l.modulus g-1
def Layer.initial (g : Nat) (l : Layer) := startValue g l.r (l.incoming g) (l.R g) l.blocks
def Layer.answer (l : Layer) := l.z-l.eps
def Layer.charge (l : Layer) := 2*l.r+1+cost l.blocks
def Layer.delay (l : Layer) := wait l.k l.r+duration l.blocks

/-- A concrete slot in an earlier layer. A short slot has only its own
value. A long slot provides a whole consecutive ladder up to V. -/
inductive Label (g : Nat) (l : Layer) : Nat → Nat → Prop where
  | long {before b after d W V pre lower c cs s ts}
      (block : l.blocks=before++b::after)
      (dw : W≤d) (lay : Packed d W b.S 0 b.gs)
      (group : b.gs=pre++lower::c::cs)
      (room : V+W≤lower.width*d) (shape : c.more=s::ts) :
      Label g l V (emitted g b.S (target g (l.initial g) after) c cs)
  | short {before b after d W pre c r cs}
      (block : l.blocks=before++b::after)
      (dw : W≤d) (lay : Packed d W b.S 0 b.gs)
      (group : b.gs=pre++c::r::cs)
      (one : c.more=[]) (two : r.more=[]) :
      Label g l 0 (emitted g b.S (target g (l.initial g) after) c (r::cs))

variable {g time base V x n : Nat} {l : Layer} {ls : List Layer}
  {net out : Graph} {bs : List Block} {book : List Entry}

theorem Label.available (h : Label g l V x)
    (pool : Pool g (l.initial g) net time l.blocks) : Powers g net time V x := by
  cases h with
  | long block dw lay group room shape =>
    exact (pool.long _ _ _ block _ _ 0 _ dw (by omega) lay _ _ _ _ group room _ _ shape).1
  | short block dw lay group one two =>
    have ready := (pool.short _ _ _ block _ _ 0 dw (by omega) lay _ _ _ _ group one two).1
    intro v hv
    simpa [show v=0 by omega] using ready

theorem Pool.later (h : Pool g x net time bs) (le : time≤base) :
    Pool g x net base bs where
  long := by
    intro before b after eq d W a V dw fit lay pre lower c cs form room s ts shape
    obtain ⟨ready,val⟩ :=
      h.long _ _ _ eq _ _ _ _ dw fit lay _ _ _ _ form room _ _ shape
    exact ⟨ready.later le,val⟩
  short := by
    intro before b after eq d W a dw fit lay pre c r cs form first second
    obtain ⟨ready,val⟩ :=
      h.short _ _ _ eq _ _ _ dw fit lay _ _ _ _ form first second
    exact ⟨ready.later le,val⟩

def Pools (g : Nat) (net : Graph) (time : Nat) (ls : List Layer) : Prop :=
  ∀ l∈ls, Pool g (l.initial g) net time l.blocks

/-- A reference either names a ladder in the seed, or uses a syntactic
location in a strictly earlier level. A long location may also serve as
an ordinary unscaled reference. -/
def Source (g : Nat) (book : List Entry) (ls : List Layer) (V x : Nat) : Prop :=
  Stock book V x ∨ ∃ l∈ls, ∃ H, V≤H ∧ Label g l H x

theorem Source.ready (h : Source g book ls V x) (cover : Covers g net time book)
    (e : Extends g net out n)
    (le : time≤base) (pools : Pools g out base ls) : Powers g out base V x := by
  rcases h with seed|⟨l,mem,H,hv,selected⟩
  · exact ((cover _ _ seed).keep e).later le
  · exact fun _ ha => selected.available (pools _ mem) _ (Nat.le_trans ha hv)

end FanIn.Mixed
