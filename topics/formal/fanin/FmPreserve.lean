import FmBound
import FmStrict

/-! Preservation of all certified low digits and harvested powers after
restricting the circuit and retaining just the earliest copy of each
value. This does not assert that redundant physical gates remain. -/
namespace FanIn.Mixed
open FanIn.Tail
variable {g time seed : Nat} {net chain : Graph} {book : List Entry} {ls : List Layer}

theorem Scheduled.preserve (hg : 2≤g) (plan : Scheduled g book seed ls)
    (pool : Pools g net time ls)
    (cut : ∀ y≤finish seed ls, Ready net time y → Ready chain time y) :
    Pools g chain time ls := by
  intro l mem
  have src := pool _ mem
  constructor
  · intro before b after eq d W a V dw fit lay pre lower c cs form room s ts shape
    obtain ⟨ready,val⟩ :=
      src.long _ _ _ eq _ _ _ _ dw fit lay _ _ _ _ form room _ _ shape
    refine ⟨?_,val⟩
    intro v hv
    have h : Label g l v (emitted g b.S (target g (l.initial g) after) c cs) :=
      .long eq dw lay form (by omega) shape
    exact cut _ (plan.label_cap hg mem h) (ready _ hv)
  · intro before b after eq d W a dw fit lay pre c r cs form first second
    obtain ⟨ready,val⟩ :=
      src.short _ _ _ eq _ _ _ dw fit lay _ _ _ _ form first second
    have h : Label g l 0 (emitted g b.S (target g (l.initial g) after) c (r::cs)) :=
      .short eq dw lay form first second
    have low := plan.label_cap hg mem h
    rw [Nat.pow_zero,Nat.one_mul] at low
    exact ⟨cut _ low ready,val⟩

end FanIn.Mixed
