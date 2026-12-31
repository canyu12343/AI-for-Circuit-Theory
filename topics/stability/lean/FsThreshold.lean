import FsPrimary
import FsPivotMove

/- The single odd probe now gives each phase at a smaller
   threshold, using the forced unit row for a prepared bank. -/
namespace FiniteShift.Seven
open RootThree Breakpoint ParitySeven Order122 Tiny Short
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
variable {N : Nat}
def pivotCutoff (N : Nat) := if N%2=0 then 128 else 480

theorem pivot_lower (s : Seed) (h : pivotCutoff N<N) :
    (if N%2=0 then 4 else 5)≤extra family (readValue N) := by
  have lower:=seed_high s
  have t:1≤N:=by unfold pivotCutoff at h;split at h <;> omega
  have a:=valid t
  have v:=valid (N:=1) (by decide)
  have p : Height (row target) 2 := by unfold Height;decide
  apply Nat.le_of_not_gt
  intro cheaper
  apply Nat.not_le.mpr lower
  refine (v.demand _).mp ?_
  unfold pivotCutoff at h
  split at cheaper
  next e =>
    rw [ite_eq_left e] at h
    have large : Pivot.Room (3+1) 4 N :=
      ⟨by omega,by rw [show 4*(2*Tight.shortCube (3+1))=128 by decide];omega⟩
    have c:=Pivot.pivot_transfer a v (prepared t) known_small_height p (by decide) (by decide)
      (by decide) (by decide) (by decide) large ((a.demand _).mpr (by omega)) (.inl (by decide))
    exact Project.shrink c (by change family.length+3≤family.length+4;omega)
  next e =>
    rw [ite_eq_right e] at h
    have large : Pivot.Room (4+1) 5 N :=
      ⟨by omega,by rw [show 5*(2*Tight.shortCube (4+1))=480 by decide];omega⟩
    exact Pivot.pivot_transfer a v (prepared t) known_small_height p (by decide) (by decide)
      (by decide) (by decide) (by decide) large ((a.demand _).mpr (by omega)) (.inr (by omega))

theorem pivot_test (s : Seed) (h : pivotCutoff N<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k := by
  have t:1≤N:=by unfold pivotCutoff at h;split at h <;> omega
  constructor
  · intro low
    rw [←value,(valid t).cost,(valid t).minimum_eq,show family.length=7 by rfl] at low
    have := pivot_lower s h
    split <;> split at this <;> omega
  intro ok
  obtain ⟨_,l,c,o,len⟩:=any_witness t
  refine ⟨_,c,o,?_⟩
  unfold Limit at len
  split at ok <;> split at len <;> omega

#print axioms pivot_lower
#print axioms pivot_test
end FiniteShift.Seven

namespace FiniteShift.Quartic
open RootThree Breakpoint Order122 Tiny Short
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
variable {N : Nat}
def pivotCutoff (N : Nat) := if N%2=0 then 288 else 864

theorem pivot_lower (s : Seed) (h : pivotCutoff N<N) :
    (if N%2=0 then 4 else 5)≤extra family (readValue N) := by
  have lower:=seed_high s
  have t:2≤N:=by unfold pivotCutoff at h;split at h <;> omega
  have a:=valid t
  have v:=valid (N:=11) (by decide)
  have p : Height (goal) 363 := by unfold Height;decide
  apply Nat.le_of_not_gt
  intro cheaper
  apply Nat.not_le.mpr lower
  refine (v.demand _).mp ?_
  unfold pivotCutoff at h
  split at cheaper
  next e =>
    rw [ite_eq_left e] at h
    have large : Pivot.Room (3+1) 9 N :=
      ⟨by omega,by rw [show 9*(2*Tight.shortCube (3+1))=288 by decide];omega⟩
    have c:=Pivot.pivot_transfer a v (prepared t) bank_size p (by decide) (by decide)
      (by decide) (by decide) (by decide) large ((a.demand _).mpr (by omega)) (.inl (by decide))
    exact Project.shrink c (by change family.length+3≤family.length+4;omega)
  next e =>
    rw [ite_eq_right e] at h
    have large : Pivot.Room (4+1) 9 N :=
      ⟨by omega,by rw [show 9*(2*Tight.shortCube (4+1))=864 by decide];omega⟩
    exact Pivot.pivot_transfer a v (prepared t) bank_size p (by decide) (by decide)
      (by decide) (by decide) (by decide) large ((a.demand _).mpr (by omega)) (.inr (by omega))

theorem pivot_test (s : Seed) (h : pivotCutoff N<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 8 else 9)≤k := by
  have t:2≤N:=by unfold pivotCutoff at h;split at h <;> omega
  constructor
  · intro low
    rw [←value,(valid t).cost,(valid t).minimum_eq,show family.length=4 by rfl] at low
    have := pivot_lower s h
    split <;> split at this <;> omega
  intro ok
  obtain ⟨l,c,o,w⟩:=upper t
  exact ⟨_,c,o,Nat.le_trans w ok⟩

#print axioms pivot_lower
#print axioms pivot_test
end FiniteShift.Quartic
