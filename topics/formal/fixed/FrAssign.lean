import Std

/-! Counting at the guard and the probes, with no prescribed placement.
The actual labels may include negative or even intermediate values. Only
capacity inequalities and equality of labels enter this module. -/
namespace Fixed.Assignment

abbrev Slot (m : Nat) := Fin (3*m + 7)

variable {m : Nat}

/-- Weight of the intended secondary word. -/
def need (i : Slot m) : Nat :=
  if i.val < 3 then 3 else if i.val < 6 then 6 else 8

/-- Maximum number of input leaves in the inspected slot, before the probe.
Indices 0..2 stand for A,B,C, 3..5 for AB,AC,BC, 6 for D.
For 0 ≤ i < m and 0 ≤ r < 3, the (r+1)st test of step i has index 7+3*i+r. -/
def cap (i : Slot m) : Nat :=
  if i.val < 3 then 3 else if i.val < 6 then 6 else if i.val = 6 then 8 else 26

private theorem onto {n : Nat} {f : Fin n → Fin n}
    (inj : Function.Injective f) : Function.Surjective f := by
  intro y
  have nd : ((List.finRange n).map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (inj eq)) (List.nodup_finRange n))
  by_cases m : y ∈ (List.finRange n).map f
  · obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact ⟨x,e⟩
  have nd' := List.nodup_cons.mpr ⟨m,nd⟩
  have bad := nd'.length_le_of_subset (l₂ := List.finRange n) (fun a _ => List.mem_finRange a)
  simp at bad
  omega

/-- A permutation mapping an initial segment into itself also preserves its complement. -/
private theorem segment {n k : Nat} {f : Fin n → Fin n} (inj : Function.Injective f)
    (kn : k ≤ n) (closed : ∀ i, i.val < k → (f i).val < k) (i : Fin n) :
    (f i).val < k ↔ i.val < k := by
  let extend := fun x : Fin k => (⟨x.val,Nat.lt_of_lt_of_le x.isLt kn⟩ : Fin n)
  let g := fun x : Fin k => (⟨(f (extend x)).val,closed (extend x) x.isLt⟩ : Fin k)
  have gi : Function.Injective g := by
    intro a b h
    have h0 := congrArg Fin.val h
    have eq : f (extend a) = f (extend b) := Fin.ext h0
    have h1 := congrArg Fin.val (inj eq)
    exact Fin.ext h1
  refine ⟨?_,closed i⟩
  intro h
  obtain ⟨x,eq⟩ := onto gi ⟨(f i).val,h⟩
  have e := congrArg Fin.val eq
  have same : f (extend x) = f i := Fin.ext e
  rw [← inj same]
  exact x.isLt

theorem preserve {σ : Slot m → Slot m} (inj : Function.Injective σ)
    (allowed : ∀ i, need (σ i) ≤ cap i) : ∀ i, need (σ i) = need i := by
  have small : ∀ i : Slot m, i.val < 3 → (σ i).val < 3 := by
    intro i h
    have b := allowed i
    unfold need cap at b
    grind
  have middle : ∀ i : Slot m, i.val < 6 → (σ i).val < 6 := by
    intro i h
    have b := allowed i
    unfold need cap at b
    grind
  intro i
  simp only [need,segment inj (by omega) small i, segment inj (by omega) middle i]

/-- Arithmetic hypotheses for the actual fixed-topology program. No gate is
preassigned to an output. Neither injectivity of probes nor uniqueness of
non-target labels is needed. -/
structure Readout (m : Nat) (V : Type) where
  value : V → Int
  leaves : V → Nat
  guard : V
  probe : Slot m → V
  p : Int
  target : Slot m → Int
  distinct : Function.Injective target
  other : ∀ i, p ≠ target i
  hasGuard : ∃ v, value v = p
  hasTargets : ∀ i, ∃ v, value v = target i
  weightGuard : ∀ v, value v = p → 32 ≤ leaves v
  weightTargets : ∀ v i, value v = target i → 32 + need i ≤ leaves v
  smallGuard : leaves guard ≤ 32
  smallRest : ∀ v, v ≠ guard → (∀ i, v ≠ probe i) → leaves v ≤ 26
  allowed : value guard = p → ∀ i j, value (probe i) = target j → need j ≤ cap i

namespace Readout

variable {V : Type} (R : Readout m V)

private theorem heavy (v : V) (h : 32 ≤ R.leaves v) :
    v = R.guard ∨ ∃ i, v = R.probe i := by
  by_cases e : v = R.guard
  · exact .inl e
  by_cases m : ∃ i, v = R.probe i
  · exact .inr m
  have := R.smallRest v e (fun i eq => m ⟨i,eq⟩)
  omega

theorem atProbe (j : Slot m) : ∃ i, R.value (R.probe i) = R.target j := by
  obtain ⟨v,h⟩ := R.hasTargets j
  have b := R.weightTargets v j h
  rcases R.heavy v (by omega) with e | ⟨i,e⟩
  · rw [e] at b
    have := R.smallGuard
    unfold need at b
    grind
  · exact ⟨i,e ▸ h⟩

theorem assign :
    R.value R.guard = R.p ∧
    ∃ σ : Slot m → Slot m, Function.Injective σ ∧ Function.Surjective σ ∧
      ∀ i, R.value (R.probe i) = R.target (σ i) ∧ need (σ i) = need i := by
  obtain ⟨φ,hφ⟩ := Classical.axiomOfChoice R.atProbe
  have inj : Function.Injective φ := by
    intro i j eq
    apply R.distinct
    rw [← hφ i,← hφ j,eq]
  obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice (onto inj)
  have one : Function.Injective σ := by
    intro i j hij
    exact (hσ i).symm.trans ((congrArg φ hij).trans (hσ j))
  have hit (i : Slot m) : R.value (R.probe i) = R.target (σ i) := by
    have := hφ (σ i)
    rwa [hσ i] at this
  have ok : R.value R.guard = R.p := by
    obtain ⟨v,hv⟩ := R.hasGuard
    rcases R.heavy v (R.weightGuard v hv) with e | ⟨i,e⟩
    · exact e ▸ hv
    · rw [e] at hv
      exact False.elim (R.other (σ i) (hv.symm.trans (hit i)))
  have eq := preserve one (fun i => R.allowed ok i (σ i) (hit i))
  exact ⟨ok,σ,one,onto one,fun i => ⟨hit i,eq i⟩⟩

end Readout
end Fixed.Assignment

#print axioms Fixed.Assignment.Readout.assign
