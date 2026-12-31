import DiPlacement

namespace Fixed.Quad
open Build

variable {x y : Int} {u v w d e a b p r : Nat}

/-- The two first gates use the free unit twice. Either port of
    their common consumer may receive the left shift. -/
theorem at_edge (hd : 2<d) (l : EqAt u a 1 1 x) (g : EqAt v b 1 1 y)
    (op : EqAt p r x y (2^d-1) ∨ EqAt p r y x (2^d-1)) : EdgeResult u v d :=
  binary_edge hd (source_eq l) (source_eq g) (gate_eq op)

theorem first_bits (hu : 2<u) (h : EqAt u a 1 1 x) (fits : x.natAbs<2^w) : u≤w := by
  have := (first_size hu h).2
  by_cases g : w<u
  · have high : (2:Nat)^w<2^u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr g
    omega
  omega

theorem EdgeResult.swap (h : EdgeResult u v d) : EdgeResult v u d := by
  constructor
  · intro hv hu
    have z := h.both hu hv
    unfold Straight WithinGap at z ⊢
    omega
  · exact fun hv hu => h.right hu hv
  exact fun hv hu => h.left hu hv

theorem EdgeResult.left16 (h : EdgeResult u v d) (hu : 2<u) (hv : v≤2) :
    WithinGap u d 16 := by
  have z := h.left hu hv
  unfold WithinGap at z ⊢
  omega

theorem EdgeResult.right16 (h : EdgeResult u v d) (hu : u≤2) (hv : 2<v) :
    WithinGap v d 16 := h.swap.left16 hv hu

def Ordinary (u v d : Nat) : Prop := 2<u ∧ 2<v ∧ Straight u v d

theorem Ordinary.swap (h : Ordinary u v d) : Ordinary v u d := by
  unfold Ordinary Straight at h ⊢
  omega

theorem EdgeResult.exceptional (h : EdgeResult u v d) (hu : 2<u)
    (bad : ¬ Ordinary u v d) : WithinGap u d 2 := by
  by_cases hv : 2<v
  · exact ((h.both hu hv).resolve_left (fun g => bad ⟨hu,hv,g⟩)).1
  exact h.left hu (by omega)

/-- An inactive neighbor and a non-straight active neighbor count
    against the same exception budget. This holds for separation five. -/
theorem one_exception (h : EdgeResult u v d) (j : EdgeResult u w e)
    (hu : 2<u) (sep : d+5≤e ∨ e+5≤d) : Ordinary u v d ∨ Ordinary u w e := by
  by_cases a : Ordinary u v d
  · exact .inl a
  by_cases b : Ordinary u w e
  · exact .inr b
  have g := h.exceptional hu a
  have f := j.exceptional hu b
  unfold WithinGap at g f
  omega

theorem direct_reference (hd : 2<d) (l : EqAt u a 1 1 (2^d-1))
    (h : EdgeResult u v e) (sep : d+3≤e ∨ e+3≤d) : Ordinary u v e := by
  have same := direct hd l
  by_cases a : Ordinary u v e
  · exact a
  have c := h.exceptional (by omega) a
  unfold WithinGap at c
  omega

/-- The exceptional radius two cannot be reduced to one, even
    for arbitrarily large labels and positive odd front values. -/
theorem tight_active (hd : 2<d) :
    EqAt (d+2) 0 1 1 (2^(d+2)-1) ∧ EqAt (d+1) 0 1 1 (2^(d+1)+1) ∧
    EqAt 0 1 (2^(d+2)-1) (2^(d+1)+1) (2^d-1) ∧
    ¬ Straight (d+2) (d+1) d ∧ ¬ WithinGap (d+2) d 1 := by
  refine ⟨.inr (.inl ?_),.inl ?_,.inr (.inl ?_),?_,?_⟩
  · simp
  · simp
  · simp only [Int.pow_zero,Int.one_mul,Int.pow_one,Int.pow_add,show (2:Int)^2=4 by decide]
    omega
  · unfold Straight
    omega
  unfold WithinGap
  omega

theorem tight_inactive (d : Nat) :
    EqAt (d+2) 0 1 1 (2^(d+2)-1) ∧ EqAt 2 0 1 1 3 ∧
    EqAt 0 2 (2^(d+2)-1) 3 (2^d-1) ∧ ¬ WithinGap (d+2) d 1 := by
  refine ⟨.inr (.inl ?_),by unfold EqAt; decide,.inr (.inl ?_),?_⟩
  · simp
  · simp only [Int.pow_zero,Int.one_mul,Int.pow_add,show (2:Int)^2=4 by decide]
    omega
  unfold WithinGap
  omega

/-- Arithmetic only. The hypotheses are the two inequalities
    established by the graph count in Section 6. -/
theorem twin_budget {F B : Nat} (bad : 10000000000*B≤2000*(F+1))
    (run : F≤390*10000000000+2419*B) :
    F<391*10000000000 ∧ 3*B<10000000000 ∧ (F≤B → B=0) := by
  omega

#print axioms at_edge
#print axioms direct
#print axioms first_size
#print axioms first_bits
#print axioms EdgeResult.left16
#print axioms EdgeResult.right16
#print axioms one_exception
#print axioms direct_reference
#print axioms at_anchor
#print axioms anchor_not_direct
#print axioms tight_active
#print axioms tight_inactive
#print axioms twin_budget
end Fixed.Quad
