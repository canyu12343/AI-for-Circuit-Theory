import FtInspect

namespace Fixed.Probes.Observed
open Four.Power Assignment Ratios

variable {m : Nat} (O : Observed m)

theorem expanded (v : Point m) : Budget (lookup O.p O.probe v) (leaves v) := by
  cases v with
  | inl a =>
    cases a with
    | none => exact O.small
    | some i =>
      exact (Budget.gate (O.gate i) O.small (O.bounded i)).weaken
        (show 32+cap i ≤ 64 by unfold cap;grind)
  | inr x => exact x.property

def asReadout : Readout m (Point m) where
  value := lookup O.p O.probe
  leaves := leaves
  guard := .inl none
  probe := fun i => .inl (some i)
  p := guardOdd
  target := fun i => request i.val
  distinct := by intro i j e; exact Fin.ext (unique e)
  other := fun i => separate _
  hasGuard := O.rootHit
  hasTargets := O.hit
  weightGuard := by
    intro v e
    have b := O.expanded v
    rw [e] at b
    rw [←guard_length]
    exact b.weight guard_ordered (by rw [guard_length];decide)
  weightTargets := by
    intro v i e
    have b := O.expanded v
    rw [e] at b
    exact requested_weight i b
  smallGuard := Nat.le_refl _
  smallRest := by
    intro v u w
    cases v with
    | inr a => exact Nat.le_refl _
    | inl a =>
      cases a with
      | none => exact (u rfl).elim
      | some i => exact (w i rfl).elim
  allowed := by
    intro e i j eq
    have h := O.gate i
    change O.p = guardOdd at e
    change O.probe i = request j.val at eq
    rw [e,eq] at h
    exact necessary h (O.bounded i)

theorem recover :
    O.p = guardOdd ∧ ∃ f : Assignment.Slot m → Assignment.Slot m, Function.Injective f ∧
      ∀ i, need (f i) = need i ∧ ∃ s t, O.inspected i = times s t (name (f i).val).value := by
  obtain ⟨e,f,hf,_,all⟩ := O.asReadout.assign
  change O.p = guardOdd at e
  refine ⟨e,f,hf,fun i => ⟨(all i).2,?_⟩⟩
  have h := O.gate i
  have q : O.probe i = request (f i).val := (all i).1
  rw [e,q] at h
  exact force h (O.bounded i) (by unfold cap;grind)

#print axioms recover
end Fixed.Probes.Observed
