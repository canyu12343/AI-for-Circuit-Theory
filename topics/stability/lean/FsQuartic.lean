import FsQuarticUpper
import FsOrder122
import FsSeven

/- Exact quartic cost from the two explicitly finite residue tests.
   The tests use exactly the modulus, parity indices, and free labels
   of atlas4/quartic.md, with the first label made positive. -/
namespace FiniteShift.Quartic
open Breakpoint RootThree Tiny Order122
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

variable {N n k t : Nat} {l : V}

def hTerms : Seven.Terms := [(-1,0),(2,1)]
def jTerms : Seven.Terms := [(15,0),(2,1)]
def kTerms : Seven.Terms := [(11,0),(2,1)]
def tTerms : Seven.Terms := [(363,0),(-122,1),(-20,2),(-88,3),(32,4)]
def goal : PolyZ := Seven.row tTerms
def bankRows : List PolyZ := [Seven.row kTerms,Seven.row jTerms,Seven.row hTerms]
def inputs : List PolyZ := oneZ::bankRows

theorem bank_rows (N : Nat) : Rows N 15 (bank (2^N)) bankRows := by
  unfold bank bankRows
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [Seven.at_row]
    simp [Seven.val,kTerms,K]
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [Seven.at_row]
    simp [Seven.val,jTerms,J]
  refine .cons (by unfold Height;decide) ?_ .nil
  rw [Seven.at_row]
  simp [Seven.val,hTerms,H]
  grind

theorem goal_row (N : Nat) : Height goal 363 ∧ atN goal N=(T (2^N):Rat) := by
  refine ⟨by unfold Height;decide,?_⟩
  rw [goal,Seven.at_row,series]
  simp only [Seven.val,tTerms]
  grind

def Search (k t : Nat) : Prop := Order122.Search k t inputs goal

instance decSearch (k t : Nat) : Decidable (Search k t) := Order122.decSearch ..

/-- These are input checks, not evaluations of the search tree. -/
theorem odd_inputs :
    (inputs.map (label 11)).map Fin.val=[1,4107,4111,4095] ∧
    (label 11 goal).val=562193955041643 := by decide

theorem even_inputs :
    (inputs.map (label 12)).map Fin.val=[1,8203,8207,8191] ∧
    (label 12 goal).val=9001151604744555 := by decide

theorem no_short_run (empty : ¬Search k t) (par : N%2=k%2)
    (steps : t≤5) (large : Room t 10 N)
    (r : FreeCut.Run (bank (2^N)) l) (out : T (2^N)∈l) : t<l.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨d,e⟩:=goal_row N
  have wt : 15*2^t+363≤2^10 := by
    have a:2^t≤(2:Nat)^5:=Nat.pow_le_pow_right (by decide) steps
    omega
  obtain ⟨q,n,b,_,W,C,len,a⟩:=lift_cut r out (supplied (bank_rows N) (by decide))
    d e (by omega) steps large wt
  exact empty (search_of_chain n (Nat.le_trans b (cap_small (Nat.le_refl 5) steps)) par C len a)

def cutoff (N : Nat) := if N%2=0 then 559 else 2160

theorem lower (even : ¬Search 12 4) (odd : ¬Search 11 5)
    (h : cutoff N<N) (c : Gap.Circuit l) (o : Gap.Outputs (targets (2^N)) l) :
    budget N ≤ l.length := by
  have n2 : 2≤N:=by unfold cutoff at h;split at h <;> omega
  obtain ⟨m,a⟩:=List.nodup_cons.mp (distinct (FreeCut.two_mono n2))
  obtain ⟨g,b⟩:=List.nodup_cons.mp a
  have nd : (1::bank (2^N)).Nodup :=
    List.nodup_cons.mpr ⟨fun e=>m (List.mem_cons_of_mem _ e),b⟩
  have sep : ∀ x∈[T (2^N)],x∉1::bank (2^N) := by
    intro x e
    rw [List.mem_singleton] at e
    subst x
    intro y
    rcases List.mem_cons.mp y with f|f
    · exact m (List.mem_cons.mpr (.inl f.symm))
    exact g f
  obtain ⟨r,has,len⟩:=FreeCut.cut (E:=bank (2^N)) (T:=[T (2^N)]) c o nd sep
  have out:=has List.mem_cons_self
  rw [show (bank (2^N)).length=3 by rfl] at len
  unfold budget
  unfold cutoff at h
  split
  next u =>
    rw [ite_eq_left u] at h
    have :=no_short_run even (N:=N) (by omega) (by decide) (room h (by decide)) r out
    omega
  next u =>
    rw [ite_eq_right u] at h
    have :=no_short_run odd (N:=N) (by omega) (by decide) (room h (by decide)) r out
    omega

theorem sharp_exact (even : ¬Search 12 4) (odd : ¬Search 11 5)
    (h : cutoff N<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n := by
  constructor
  · rintro ⟨l,c,o,len⟩
    exact Nat.le_trans (lower even odd h c o) len
  intro a
  have n2 : 2≤N:=by unfold cutoff at h;split at h <;> omega
  obtain ⟨l,c,o,len⟩:=upper n2
  exact ⟨l,c,o,Nat.le_trans len a⟩

theorem quartic_finite (even : ¬Search 12 4) (odd : ¬Search 11 5)
    (h : 2160<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n :=
  sharp_exact even odd (by unfold cutoff;split <;> omega) n

#print axioms odd_inputs
#print axioms even_inputs
#print axioms no_short_run
#print axioms sharp_exact
#print axioms quartic_finite
end FiniteShift.Quartic
