import FsGlue

/- The even lower bound is also forced by a single small odd index.
   Keeping the bank's explicit ordered lifts lets us use the general
   mixed-component transfer, without adding a second finite hypothesis. -/
namespace FiniteShift.Seven
open RootThree Breakpoint ParitySeven Order122 Tiny Short
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
variable {N : Nat} {q : Int}

def factor (N : Nat) (q i : Int) : Mon := ⟨tw (N*i),q*i⟩

theorem factor_mul (N : Nat) (q i j : Int) :
    factor N q i*factor N q j=factor N q (i+j) := by
  change Mon.mk (_*_) (_+_)=Mon.mk _ _
  simp [factor,Int.mul_add,tw_add]

theorem unit_lift (N : Nat) (q : Int) : lifted oneZ N q=[1] := by
  simp [oneZ,lifted,packet,show (1:Mon)=Mon.mk 1 0 from rfl]

theorem material {p : PolyZ} (h : 1≤N)
    (m : p∈bankRows) (q : Int) : nonzero (lifted p N q) := by
  apply packet_live
  change atN p N≠0
  have d:p∈family:=List.mem_cons_of_mem _ m
  rw [(valid h).value _ d]
  simp only [ne_eq,Rat.intCast_eq_zero_iff]
  have:=(valid h).positive _ d
  omega

theorem unit_signed : SignedPower (1:Mon).r := ⟨0,.inl (by simp)⟩

theorem emit {G : Cells} {p : PolyZ} {a b : Poly} (i : Int) (h : 1≤N)
    (m : p∈bankRows) (g : Formal G) (x : a∈G) (y : b∈G)
    (eq : Poly.Equal (lifted p N q) (scaleP 1 a++scaleP (factor N q i) b)) :
    Formal (lifted p N q::G) :=
  .step g x y unit_signed ⟨_,.inl rfl⟩ eq (material h m q)

theorem put1 (h : 1≤N) (q : Int) :
    Formal (lifted (row cOne) N q::[[1]]) := by
  refine emit 15 h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) (Formal.base)
    (List.mem_cons_self) (List.mem_cons_self) ?_
  intro z
  have l1 : lifted (row cOne) N q=[1,factor N q 15] := by
    simp [row,cOne,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  rw [l1]
  simp only [scaleP,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Mon.one_mul,Mon.mul_one,Poly.coeff,Poly.test,Rat.add_zero]
  all_goals first | rfl | grind only

theorem put2 (h : 1≤N) (q : Int) :
    Formal (lifted (row cTwo) N q::lifted (row cOne) N q::[[1]]) := by
  refine emit 14 h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) (put1 h q)
    (List.mem_cons_of_mem _ (List.mem_cons_self)) (List.mem_cons_self) ?_
  intro z
  have l2 : lifted (row cTwo) N q=[1,factor N q 14,factor N q 29] := by
    simp [row,cTwo,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  have l1 : lifted (row cOne) N q=[1,factor N q 15] := by
    simp [row,cOne,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  rw [l2,l1]
  simp only [scaleP,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Mon.one_mul,Mon.mul_one,factor_mul,Poly.coeff,Poly.test,Rat.add_zero]
  all_goals first | rfl | grind only

theorem put3 (h : 1≤N) (q : Int) :
    Formal (lifted (row c) N q::lifted (row cTwo) N q::lifted (row cOne) N q::[[1]]) := by
  refine emit 2 h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (put2 h q)
    (List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) ?_
  intro z
  have l3 : lifted (row c) N q=[1,factor N q 2,factor N q 14,factor N q 29] := by
    simp [row,c,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  have l2 : lifted (row cTwo) N q=[1,factor N q 14,factor N q 29] := by
    simp [row,cTwo,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  rw [l3,l2]
  simp only [scaleP,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Mon.one_mul,Mon.mul_one,Poly.coeff,Poly.test,Rat.add_zero]
  all_goals first | rfl | grind only

theorem put4 (h : 1≤N) (q : Int) :
    Formal (lifted (row dOne) N q::lifted (row c) N q::lifted (row cTwo) N q::lifted (row cOne) N q::[[1]]) := by
  refine emit 4 h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))) (put3 h q)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))) ?_
  intro z
  have l4 : lifted (row dOne) N q=[1,factor N q 4] := by
    simp [row,dOne,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  rw [l4]
  simp only [scaleP,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Mon.one_mul,Mon.mul_one,Poly.coeff,Poly.test,Rat.add_zero]
  all_goals first | rfl | grind only

theorem put5 (h : 1≤N) (q : Int) :
    Formal (lifted (row dTwo) N q::lifted (row dOne) N q::lifted (row c) N q::lifted (row cTwo) N q::lifted (row cOne) N q::[[1]]) := by
  refine emit 2 h (List.mem_cons_of_mem _ (List.mem_cons_self)) (put4 h q)
    (List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))) ?_
  intro z
  have l5 : lifted (row dTwo) N q=[1,factor N q 2,factor N q 4] := by
    simp [row,dTwo,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  have l4 : lifted (row dOne) N q=[1,factor N q 4] := by
    simp [row,dOne,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  rw [l5,l4]
  simp only [scaleP,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Mon.one_mul,Mon.mul_one,Poly.coeff,Poly.test,Rat.add_zero]
  all_goals first | rfl | grind only

theorem put6 (h : 1≤N) (q : Int) :
    Formal (lifted (row d) N q::lifted (row dTwo) N q::lifted (row dOne) N q::lifted (row c) N q::lifted (row cTwo) N q::lifted (row cOne) N q::[[1]]) := by
  refine emit 12 h (List.mem_cons_self) (put5 h q)
    (List.mem_cons_self) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))) ?_
  intro z
  have l6 : lifted (row d) N q=[1,factor N q 2,factor N q 4,factor N q 12] := by
    simp [row,d,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  have l5 : lifted (row dTwo) N q=[1,factor N q 2,factor N q 4] := by
    simp [row,dTwo,lifted,packet,factor,show (1:Mon)=Mon.mk 1 0 from rfl]
  rw [l6,l5]
  simp only [scaleP,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    Mon.one_mul,Mon.mul_one,Poly.coeff,Poly.test,Rat.add_zero]
  all_goals first | rfl | grind only

theorem prepared (h : 1≤N) : Prepared bankRows N := by
  intro q
  refine ⟨Printed N q bankRows ++ [[1]],put6 h q,by simp [Printed],?_⟩
  intro x m
  rw [Printed,List.map_cons,unit_lift] at m
  rcases List.mem_cons.mp m with rfl|e
  · exact List.mem_append_right _ List.mem_cons_self
  exact List.mem_append_left _ e

theorem known_small_height : ∀ p∈bankRows,Height p 1 := by
  unfold bankRows
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro p m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Height <;> decide

theorem seed_moves (s : Seed) (h : shortCutoff N<N) :
    (if N%2=0 then 4 else 5)≤extra family (readValue N) := by
  have lower:=seed_high s
  have t:1≤N:=by unfold shortCutoff at h;split at h <;> omega
  have a:=valid t
  have v:=valid (N:=1) (by decide)
  have p : Height (row target) 2 := by unfold Height;decide
  apply Nat.le_of_not_gt
  intro cheaper
  apply Nat.not_le.mpr lower
  refine (v.demand _).mp ?_
  unfold shortCutoff at h
  split at cheaper
  next e =>
    rw [ite_eq_left e] at h
    have large : Wide (3+1) 4 N :=
      ⟨by omega,by rw [show 4*Tight.shortCube (3+1+1)=192 by decide];omega⟩
    have c:=move_bank a v (prepared t) known_small_height p (by decide) (by decide)
      (by decide) large ((a.demand _).mpr (by omega)) (.inl (by decide))
    exact Project.shrink c (by change family.length+3≤family.length+4;omega)
  next e =>
    rw [ite_eq_right e] at h
    have large : Wide (4+1) 5 N :=
      ⟨by omega,by rw [show 5*Tight.shortCube (4+1+1)=800 by decide];omega⟩
    exact move_bank a v (prepared t) known_small_height p (by decide) (by decide)
      (by decide) large ((a.demand _).mpr (by omega)) (.inr (by omega))

theorem one_test (s : Seed) (h : shortCutoff N<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k := by
  have t:1≤N:=by unfold shortCutoff at h;split at h <;> omega
  constructor
  · intro low
    rw [←value,(valid t).cost,(valid t).minimum_eq,show family.length=7 by rfl] at low
    have := seed_moves s h
    split <;> split at this <;> omega
  intro ok
  obtain ⟨_,l,c,o,len⟩:=any_witness t
  refine ⟨_,c,o,?_⟩
  unfold Limit at len
  split at ok <;> split at len <;> omega

#print axioms prepared
#print axioms seed_moves
#print axioms one_test
end FiniteShift.Seven
