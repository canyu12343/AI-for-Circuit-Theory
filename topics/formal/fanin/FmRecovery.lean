import FmPool

/-! Segment-level pool interface. All candidate choices in every block
are certified simultaneously. No assumption that a label is distinct
from other labels, nor any promise about future consumers. -/
namespace FanIn.Mixed
open FanIn.Tail

structure Pool (g x : Nat) (net : Graph) (time : Nat) (bs : List Block) : Prop where
  long : ∀ before b after, bs=before++b::after →
    ∀ d W a V, W≤d → a+W≤2*d → Packed d W b.S 0 b.gs →
    ∀ pre lower c cs, b.gs=pre++lower::c::cs → V+W≤lower.width*d →
    ∀ s ts, c.more=s::ts →
    let y := emitted g b.S (target g x after) c cs
    Powers g net time V y ∧ y%g^a=(c.first.value+g^(s.pos-c.pos)*s.value)%g^a
  short : ∀ before b after, bs=before++b::after →
    ∀ d W a, W≤d → a+W≤2*d → Packed d W b.S 0 b.gs →
    ∀ pre c r cs, b.gs=pre++c::r::cs → c.more=[] → r.more=[] →
    let y := emitted g b.S (target g x after) c (r::cs)
    Ready net time y ∧
      y%g^a=(c.first.value+(g-1)*g^(r.pos-c.pos)*r.first.value)%g^a

variable {g base x k d n time : Nat} {net out : Graph}
  {bs before after : List Block} {b : Block}

theorem within_segment (base : Nat) :
    base+duration after+b.S+b.gs.length ≤ base+duration (before++b::after) := by
  have le := duration_suffix (bs:=b::after) before
  simp only [duration,Block.duration,List.map_append,List.map_cons,List.sum_append,
    List.sum_cons] at le ⊢
  omega

theorem Recovered.pool (h : Recovered g x base net bs) :
    Pool g x net (base+duration bs) bs where
  long := by
    intro before b after eq d W a V dw fit lay pre lower c cs form room s ts shape
    subst bs
    have har := (Recovered.suffix (before:=before) (bs:=b::after) h).2
    have hi := within_segment (before:=before) (b:=b) (after:=after) base
    rw [form] at har hi lay
    exact Harvest.long har hi lay dw room shape fit
  short := by
    intro before b after eq d W a dw fit lay pre c r cs form first second
    subst bs
    have har := (Recovered.suffix (before:=before) (bs:=b::after) h).2
    have hi := within_segment (before:=before) (b:=b) (after:=after) base
    rw [form] at har hi lay
    exact Harvest.short har hi lay dw first second fit

theorem Pool.keep (h : Pool g x net time bs) (e : Extends g net out n) :
    Pool g x out time bs where
  long := by
    intro before b after eq d W a V dw fit lay pre lower c cs form room s ts shape
    obtain ⟨ready,val⟩ :=
      h.long _ _ _ eq _ _ _ _ dw fit lay _ _ _ _ form room _ _ shape
    exact ⟨ready.keep e,val⟩
  short := by
    intro before b after eq d W a dw fit lay pre c r cs form first second
    obtain ⟨ready,val⟩ :=
      h.short _ _ _ eq _ _ _ dw fit lay _ _ _ _ form first second
    exact ⟨e.saved ready,val⟩

end FanIn.Mixed
