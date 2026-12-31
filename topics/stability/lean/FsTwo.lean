import FsSeed

/- The same two small probes can also drive the sharper unrestricted
   cut theorems. All inputs, including a free zero, are displayed. -/
namespace FiniteShift.Seven
open Breakpoint Tiny ParitySeven Order122
set_option Elab.async false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
variable {N t L : Nat} {l : List Int}


def EvenSeed : Prop :=
  ¬Back [0,1,16777489,273,257,288230376420147217,288230376420147201,1073741825]
    4 [18016606664000355]

theorem odd_probe (s : Seed) :
    ¬Order122.Search 1 5 (oneZ::bankRows) (row target) := by
  intro hit
  apply s
  rw [show (285973025227178009:Value)=label 1 (row target) by decide]
  apply visit_back (show Order122.Visit (label 1 (row target)) 5 ((oneZ::bankRows).map (label 1)) from hit)
  rw [show (oneZ::bankRows).map (label 1)=[1,4117,21,17,536887301,536887297,32769] by decide]
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem even_probe (s : EvenSeed) :
    ¬Order122.Search 2 4 (oneZ::bankRows) (row target) := by
  intro hit
  apply s
  rw [show (18016606664000355:Value)=label 2 (row target) by decide]
  apply visit_back (show Order122.Visit (label 2 (row target)) 4 ((oneZ::bankRows).map (label 2)) from hit)
  rw [show (oneZ::bankRows).map (label 2)=
    [1,16777489,273,257,288230376420147217,288230376420147201,1073741825] by decide]
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem residue_lower {k : Nat} (empty : ¬Order122.Search k t (oneZ::bankRows) (row target))
    (par : N%2=k%2) (s : t≤5)
    (large : Room t L N) (mass : 2*2^t+2≤2^L)
    (r : FreeCut.Run (bank (2^N)) l) (out : T (2^N)∈l) : t<l.length := by
  apply Classical.byContradiction
  intro h
  have rp : Height (row target) 2 ∧ atN (row target) N=(T (2^N):Rat) ∧
      Rows N 2 (bank (2^N)) bankRows := by
    have a:=rows N
    unfold targets at a
    cases a with
    | cons d e b => exact ⟨d,e,b⟩
  obtain ⟨d,e,b⟩:=rp
  obtain ⟨q,n,bq,_,W,C,len,a⟩:=lift_cut r out (supplied b (by decide)) d e (by omega)
    s large mass
  exact empty (search_of_chain n (Nat.le_trans bq (cap_small (Nat.le_refl 5) s)) par C len a)


theorem two_lower (one : Seed) (two : EvenSeed) (h : compactCutoff N<N) : NoShorter N := by
  intro l r x
  unfold compactCutoff at h
  unfold Limit
  split
  next e =>
    rw [ite_eq_left e] at h
    exact residue_lower (L:=6) (even_probe two) (by omega) (by decide)
      (room h (by decide)) (by decide) r x
  next e =>
    rw [ite_eq_right e] at h
    exact residue_lower (L:=7) (odd_probe one) (by omega) (by decide)
      (room h (by decide)) (by decide) r x

theorem two_probes (one : Seed) (two : EvenSeed) (h : compactCutoff N<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k :=
  any_exact (by unfold compactCutoff at h;split at h <;> omega) (two_lower one two h) k

#print axioms two_probes
end FiniteShift.Seven
