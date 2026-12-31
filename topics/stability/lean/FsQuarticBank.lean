import FsBank

/- One odd finite check for the quartic. The first three targets are
   available by a uniform three-gate program, and the unrestricted
   optimum, not a prescribed topology, is compared at the two ends. -/
namespace FiniteShift.Quartic
open RootThree Breakpoint Order122 Tiny Short
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
variable {N : Nat} {q : Int}

def family := goal::bankRows

theorem wide_bank_rows (N : Nat) : Rows N 363 (bank (2^N)) bankRows := by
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


theorem all_rows (N : Nat) : Rows N 363 (targets (2^N)) family :=
  .cons (goal_row N).1 (goal_row N).2 (wide_bank_rows N)

theorem valid (h : 2≤N) : Valid family N (readValue N) := by
  obtain ⟨l,c,o,_⟩:=upper h
  exact (all_rows N).valid (by omega) (distinct (FreeCut.two_mono h)) c o

theorem value (N : Nat) : family.map (readValue N)=targets (2^N) := (all_rows N).decode.1

theorem material {p : PolyZ} (h : 2≤N)
    (m : p∈bankRows) (q : Int) : nonzero (lifted p N q) := by
  apply packet_live
  change atN p N≠0
  have d:p∈family:=List.mem_cons_of_mem _ m
  rw [(valid h).value _ d]
  simp only [ne_eq,Rat.intCast_eq_zero_iff]
  have:=(valid h).positive _ d
  omega

def line (t : Int) (N : Nat) (q : Int) : Poly := [⟨t,0⟩,⟨2*tw N,q⟩]

theorem last_code (N : Nat) (q : Int) :
    Printed N q bankRows=[line 11 N q,line 15 N q,line (-1) N q] := by
  simp [Printed,bankRows,Seven.row,kTerms,jTerms,hTerms,lifted,packet,line]

theorem bank_program (h : 2≤N) (q : Int) :
    Formal (Printed N q bankRows ++ [[1]]) := by
  have zn : ∀ p∈Printed N q bankRows,nonzero p := by
    intro x m
    obtain ⟨p,e,rfl⟩:=List.mem_map.mp m
    exact material h e q
  rw [last_code] at zn ⊢
  let y:Mon:=⟨2*tw N,q⟩
  have si:SignedPower y.r := by
    apply Breakpoint.Dyadic.mul (show SignedPower 2 from ⟨1,.inl (by decide)⟩)
    exact ⟨_,.inl rfl⟩
  have a : Formal [line (-1) N q,[1]] := by
    refine .step (a:=⟨-1,0⟩) (b:=y) .base List.mem_cons_self List.mem_cons_self
      ⟨0,.inr (by decide)⟩ si ?_ (zn _ (by simp))
    intro i
    simp [scaleP,Mon.mul_one,line,y]
  have b : Formal [line 15 N q,line (-1) N q,[1]] := by
    refine .step (a:=1) (b:=⟨16,0⟩) a List.mem_cons_self (by exact List.mem_cons_of_mem _ List.mem_cons_self)
      Seven.unit_signed ⟨4,.inl (by decide)⟩ ?_ (zn _ (by simp))
    intro i
    simp [scaleP,Mon.mul_one,Mon.one_mul,line,Poly.coeff,Poly.test,Mon.test]
    grind
  refine .step (a:=1) (b:=⟨-4,0⟩) b List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    Seven.unit_signed ⟨2,.inr (by decide)⟩ ?_ (zn _ List.mem_cons_self)
  intro i
  simp [scaleP,Mon.mul_one,Mon.one_mul,line,Poly.coeff,Poly.test,Mon.test]
  grind

theorem prepared (h : 2≤N) : Prepared bankRows N := by
  intro q
  refine ⟨Printed N q bankRows ++ [[1]],bank_program h q,by simp [Printed],?_⟩
  intro x m
  rw [Printed,List.map_cons,Seven.unit_lift] at m
  rcases List.mem_cons.mp m with rfl|e
  · exact List.mem_append_right _ List.mem_cons_self
  exact List.mem_append_left _ e

theorem bank_size : ∀ p∈bankRows,Height p 15 := by
  unfold bankRows
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro p m
  rcases m with rfl|rfl|rfl <;> unfold Height <;> decide

def Seed : Prop := ¬Back [0,1,4107,4111,4095] 5 [562193955041643]

theorem seed_high (seed : Seed) : 4<extra family (readValue 11) := by
  have a:=valid (N:=11) (by decide)
  apply Nat.lt_of_not_ge
  intro b
  obtain ⟨l,r,t,m⟩:=separate_paid (T:=bankRows) (P:=goal) a ((a.demand _).mpr b)
  rw [(bank_rows 11).decode.1] at r
  have v : readValue 11 goal=T (2^11) := by
    have p:=value 11
    rw [family,List.map_cons,targets] at p
    exact (List.cons.inj p).1
  rw [v] at t
  have e : imageInt (T (2^11))=562193955041643:=by decide
  apply seed
  rw [←e]
  apply integer_back r t m
  rw [show (1::bank (2^11)).map imageInt=[1,4107,4111,4095] by decide]
  exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem seed_moves (s : Seed) (h : shortCutoff N<N) :
    (if N%2=0 then 4 else 5)≤extra family (readValue N) := by
  have lower:=seed_high s
  have t:2≤N:=by unfold shortCutoff at h;split at h <;> omega
  have a:=valid t
  have v:=valid (N:=11) (by decide)
  have p : Height (goal) 363 := by unfold Height;decide
  apply Nat.le_of_not_gt
  intro cheaper
  apply Nat.not_le.mpr lower
  refine (v.demand _).mp ?_
  unfold shortCutoff at h
  split at cheaper
  next e =>
    rw [ite_eq_left e] at h
    have large : Wide (3+1) 9 N :=
      ⟨by omega,by rw [show 9*Tight.shortCube (3+1+1)=432 by decide];omega⟩
    have c:=move_bank a v (prepared t) bank_size p (by decide) (by decide)
      (by decide) large ((a.demand _).mpr (by omega)) (.inl (by decide))
    exact Project.shrink c (by change family.length+3≤family.length+4;omega)
  next e =>
    rw [ite_eq_right e] at h
    have large : Wide (4+1) 9 N :=
      ⟨by omega,by rw [show 9*Tight.shortCube (4+1+1)=1440 by decide];omega⟩
    exact move_bank a v (prepared t) bank_size p (by decide) (by decide)
      (by decide) large ((a.demand _).mpr (by omega)) (.inr (by omega))

theorem one_test (s : Seed) (h : shortCutoff N<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 8 else 9)≤k := by
  have t:2≤N:=by unfold shortCutoff at h;split at h <;> omega
  constructor
  · intro low
    rw [←value,(valid t).cost,(valid t).minimum_eq,show family.length=4 by rfl] at low
    have := seed_moves s h
    split <;> split at this <;> omega
  intro ok
  obtain ⟨l,c,o,w⟩:=upper t
  exact ⟨_,c,o,Nat.le_trans w ok⟩

#print axioms prepared
#print axioms seed_moves
#print axioms one_test
end FiniteShift.Quartic
