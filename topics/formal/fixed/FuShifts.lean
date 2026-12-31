import FuGate

namespace Fixed.Build

def EqAt (p r : Nat) (x y z : Int) : Prop :=
  2^p*x+y=2^r*z ∨ 2^p*x-y=2^r*z ∨ y-2^p*x=2^r*z

variable {x y z : Int} {p r w : Nat}

theorem even_shift (x : Int) (p : Nat) (pos : 0<p) : (2:Int) ∣ 2^p*x := by
  refine ⟨2^(p-1)*x,?_⟩
  rw [←Int.mul_assoc,Int.mul_comm 2 (2^(p-1)),←Int.pow_succ,
    show (p-1).succ=p by omega]

theorem one_zero (odd : Odd y) (h : EqAt p r x y z) : p=0 ∨ r=0 := by
  by_cases a : p=0
  · exact .inl a
  by_cases b : r=0
  · exact .inr b
  have l := even_shift x p (by omega)
  have u := even_shift z r (by omega)
  apply False.elim
  apply odd.odd
  rcases h with e|e|e <;> omega

theorem shift_le (ox : Odd x) (by' : y.natAbs < 2^w) (bz : z.natAbs < 2^w)
    (h : 2^p*x ≤ y+z) : p ≤ w := by
  have d : (2:Int)^p ≤ 2^p*x :=
    Int.le_of_dvd (Int.mul_pos (Int.pow_pos (by decide)) ox.pos) ⟨_,rfl⟩
  have a : (↑((2:Nat)^p) : Int) = 2^p := Int.natCast_pow 2 p
  have s : (2:Nat)^p < 2^(w+1) := by rw [Nat.pow_succ]; omega
  have u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp s
  omega

/-- For odd inputs, the left and exact right shifts cannot both be
    positive. The three physical values control both distances. -/
theorem shift_bound (ox : Odd x) (oy : Odd y) (oz : Odd z)
    (bx : x.natAbs < 2^w) (by' : y.natAbs < 2^w) (bz : z.natAbs < 2^w)
    (h : EqAt p r x y z) : p≤w ∧ r≤w := by
  have px := ox.pos
  have py := oy.pos
  have pz := oz.pos
  rcases one_zero oy h with rfl|rfl
  · refine ⟨Nat.zero_le _,shift_le oz bx by' ?_⟩
    unfold EqAt at h
    rw [Int.pow_zero,Int.one_mul] at h
    omega
  refine ⟨shift_le ox by' bz ?_,Nat.zero_le _⟩
  unfold EqAt at h
  rw [Int.pow_zero,Int.one_mul] at h
  omega

def Limited (w : Nat) (x y z : Int) : Prop :=
  ∃ p r : Nat, p≤w ∧ r≤w ∧ (EqAt p r x y z ∨ EqAt p r y x z)

theorem RealGate.limited (g : RealGate x y z)
    (bx : x.natAbs < 2^w) (by' : y.natAbs < 2^w) (bz : z.natAbs < 2^w) :
    Limited w x y z := by
  rcases g.rule with ⟨p,r,h⟩|⟨p,r,h⟩
  · have b := shift_bound g.fst g.snd g.out bx by' bz (p:=p) (r:=r) h
    exact ⟨p,r,b.1,b.2,.inl h⟩
  have b := shift_bound g.snd g.fst g.out by' bx bz (p:=p) (r:=r) h
  exact ⟨p,r,b.1,b.2,.inr h⟩

#print axioms shift_bound
#print axioms RealGate.limited
end Fixed.Build
