import FsFinite

/- The even case has only three helpers, hence denominator at most 48.
   The field with p=53 always suffices there. Three finite exclusions
   are enough for the full alternating statement. -/
namespace FiniteShift
open Breakpoint RootThree
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

variable {z : Int} {N M : Nat} {B : V} {Z : List PolyZ} {goal : PolyZ}

/-- With three helpers, p=53 is available for every denominator. -/
theorem three_helpers (nd : (1::z::B).Nodup) (pres : Rows N M (z::B) (goal::Z))
    (m : 1≤M) (large : onset 3 M<N)
    (c53 : Excluded 53 (N%2) 4 Z goal) :
    ¬ FreeCut.Cost (z::B) ((z::B).length+3) := by
  intro c
  obtain ⟨P,model,words⟩:=pres.dictionary nd
  have d:=(List.nodup_cons.mp nd).2
  obtain ⟨q,n,b,G,f,len,covers⟩:=lift_cost c d model m large
  rw [show size 3=48 by decide] at b
  have h : q%(53:Int)≠0 := by omega
  have inv := inverse_of_table (p:=53) q h (by decide)
  exact exclude_formal (k:=3) 53 c53 inv d model words f len covers

namespace Seven
open ParitySeven

/-- The only external mathematical hypotheses for the strongest
    theorem in this file. All three searches are over finite indices. -/
def ThreeChecks : Prop :=
  ¬ Search 53 0 4 ∧ ¬ Search 43 1 5 ∧ ¬ Search 53 1 5

def cutoff (N : Nat) : Nat := if N%2=0 then 2304 else 26880

theorem lower_three (checked : ThreeChecks) {N : Nat} (h : cutoff N<N) :
    ¬ FreeCut.Cost (targets (2^N)) (if N%2=0 then 10 else 11) := by
  unfold cutoff at h
  have h2 : 2≤N := by split at h <;> omega
  have nd:=(witness h2).1
  simp only [ThreeChecks,Search,visit_iff] at checked
  obtain ⟨even,odd43,odd53⟩:=checked
  split
  next e =>
    rw [ite_eq_left e] at h
    have t : onset 3 2<N := by rw [show onset 3 2=2304 by decide];exact h
    apply three_helpers nd (rows N) (by decide) t
    rw [e]
    exact even
  next x =>
    rw [ite_eq_right x] at h
    have e : N%2=1 := by omega
    have t : onset 4 2<N := by rw [show onset 4 2=26880 by decide];exact h
    apply finite_lower nd (rows N) (by decide) t (by decide)
    · rw [e];exact odd43
    rw [e];exact odd53

theorem sharp_exact (checked : ThreeChecks) {N : Nat} (h : cutoff N<N) (budget : Nat) :
    FreeCut.Cost (targets (2^N)) budget ↔ (if N%2=0 then 11 else 12)≤budget := by
  constructor
  · rintro ⟨l,c,o,len⟩
    apply Classical.byContradiction
    intro t
    apply lower_three checked h
    exact ⟨l,c,o,by split <;> split at t <;> omega⟩
  intro bound
  unfold cutoff at h
  have h2 : 2≤N := by split at h <;> omega
  obtain ⟨_,_,l,c,o,len⟩:=witness h2
  unfold Limit at len
  exact ⟨l,c,o,by split at bound <;> split at len <;> omega⟩

/-- A uniform version for direct use, with the three premises unbundled. -/
theorem seven_finite
    (even53 : ¬ Search 53 0 4)
    (odd43 : ¬ Search 43 1 5)
    (odd53 : ¬ Search 53 1 5)
    {N : Nat} (h : 26880<N) (budget : Nat) :
    FreeCut.Cost (targets (2^N)) budget ↔ (if N%2=0 then 11 else 12)≤budget :=
  sharp_exact ⟨even53,odd43,odd53⟩ (by unfold cutoff;split <;> omega) budget

theorem no_shorter_three (checked : ThreeChecks) {N : Nat} (h : cutoff N<N) :
    ParitySeven.NoShorter N := by
  dsimp only [ParitySeven.NoShorter]
  intro l r m
  have h2 : 1≤N := by unfold cutoff at h;split at h <;> omega
  have c:=append_bank r (bankOK h2 rfl)
  have out : Gap.Outputs (targets (2^N)) (l++bank (2^N)) := by
    intro t ht
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp ht with rfl|j
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ j
  have b:=(sharp_exact checked h _).mp ⟨_,c,out,Nat.le_refl _⟩
  rw [List.length_append,show (bank (2^N)).length=6 by rfl] at b
  unfold Limit
  split <;> split at b <;> omega

#print axioms no_shorter_three
#print axioms three_helpers
#print axioms sharp_exact
#print axioms seven_finite
end Seven
end FiniteShift
