import SevenBase
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

theorem Isame {x y : Int} {n m : Nat}
    (ox : IsOdd x) (oy : IsOdd y) (py : 0<y) (eq : 2^n*x=2^m*y) : x=y := by
  have hx := fact (Int.mul_pos (positive m) py) ox eq.symm
  have hy := fact (Int.mul_pos (positive m) py) oy rfl
  exact hx.2.symm.trans hy.2

theorem lift_gate {u : Nat} (hu : 1≤u) {x y z : Int} (e : z=2^u*x+y ∨ z=2^u*x-y) :
    Gate x y z := .inl ⟨u,hu,by omega⟩

theorem pmul_le {x y : Int} {r : Nat} (e : 2^r*x≤2^r*y) : x≤y := by
  apply Classical.byContradiction;intro no
  have := Int.mul_lt_mul_of_pos_left (by omega : y<x) (positive r)
  omega

theorem pmul_lt {x y : Int} {r : Nat} (e : 2^r*x<2^r*y) : x<y := by
  apply Classical.byContradiction;intro no
  have := Int.mul_le_mul_of_nonneg_left (by omega : y≤x) (Int.le_of_lt (positive r))
  omega

theorem pmul_abs {x y : Int} {r : Nat} (e : -(2^r*y)<2^r*x ∧ 2^r*x<2^r*y) :
    -y<x ∧ x<y := ⟨pmul_lt (by rw [Int.mul_neg];exact e.1), pmul_lt e.2⟩

theorem pow_gap {x y : Int} {r : Nat} (e : x=2^r*y) (sm : -2^r<x ∧ x<2^r) : x=0 := by
  have d : -(2^r*1)<2^r*y ∧ 2^r*y<2^r*1 := by rw [← e,Int.mul_one];exact sm
  have := pmul_abs d
  rw [e,show y=0 by omega,Int.mul_zero]

structure Low (w : Nat) (M J H a B C d b c η : Int) (p r s u : Nat) (f : Int)
    : Prop extends Stage w M J H a B C d b c η p r s where
  topShift : r≤w-2
  first : p=r+u
  ulim : w-4≤u
  smallF : -M<f ∧ f<M
  oddF : IsOdd f
  eqF : 2^r*f=b-c
  eqJ : J=2^u*a+f

theorem Stage.split (z : Stage w M J H a B C d b c η p r s) (ng : ¬ Single (b+η*J)) :
    ∃ u f, Low w M J H a B C d b c η p r s u f := by
  have rp := z.first_bound ng
  have pp := z.scale_bound
  have hw := z.hw
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show r≤p by omega)
  let f := J-2^u*a
  have eqJ : J=2^u*a+f := by unfold f;omega
  have eqF : 2^r*f=b-c := by
    have eq1 := z.eq1
    rw [hu,Int.pow_add] at eq1
    have eq2 := z.eq2
    grind
  have smallF : -M<f ∧ f<M := by
    apply pmul_abs (r:=r)
    have bb := z.sb'.bounds z.sb
    have cc := z.sc'.bounds z.sc
    have := Int.mul_le_mul_of_nonneg_right (up z.pr) (show 0≤M by omega)
    omega
  exact ⟨u,f,z,rp,hu,by omega,smallF,oddshift z.oj (by omega : 1≤u) eqJ,eqF,eqJ⟩

namespace Low
variable (z : Low w M J H a B C d b c η p r s u f)
include z

theorem posU : 1≤u := by have := z.hw;have := z.ulim;omega

theorem joint : 2^s*d=2^u*((2^r+η)*a)+(b+η*f) := by
  have e1 := z.eq1
  have e3 := z.eq3
  have ej := z.eqJ
  rw [z.first,Int.pow_add] at e1
  grind

theorem bounded_u (nz : b+η*f≠0) : u≤w := by
  apply Classical.byContradiction;intro no
  have hw := z.toStage.last_bound
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show w+1≤u by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show w+1≤s by omega)
  have ej := z.joint
  rw [hi,hj,Int.pow_add,Int.pow_add] at ej
  apply nz
  apply pow_gap (r:=w+1) (y:=2^j*d-2^i*((2^r+η)*a))
  · grind
  rw [Int.pow_succ,←z.base]
  have := z.sb'.bounds z.sb
  have := z.smallF
  rcases z.sign with e|e <;> subst η <;> omega

theorem shifted_odd : IsOdd ((2^r+η)*a) := by
  apply oddshift (x:=η*a) (u:=r) (y:= -a) (unit_odd z.sa.2.2 z.sign) z.pr
  grind

theorem flat (e : b+η*f=0) :
    Gate a B J ∧ Gate B B C ∧ Gate a a d := by
  have ej := z.joint
  rw [e,Int.add_zero] at ej
  have ed := Isame z.shifted_odd z.sd.2.2 z.sd.1 ej.symm
  have ep := Int.mul_le_mul_of_nonneg_right (up z.pr) (Int.le_of_lt z.sb.1)
  have pb := z.sb.1
  have pc := z.sc.1
  have eb := z.sb'
  have ec := z.sc'
  have ec' := z.eqF
  have ej' := z.eqJ
  have sign := z.sign
  have gateA : Gate a B J := by
    apply lift_gate z.posU
    unfold Signed at eb
    rcases sign with h|h <;> subst η <;> omega
  have gateB : Gate B B C := by
    apply lift_gate z.pr
    suffices k : c=b+η*(2^r*b) by
      rcases eb with h|h <;> rcases sign with v|v <;>
        rw [h,v] at k <;> (try simp only [Int.mul_neg] at k) <;> unfold Signed at ec <;> omega

    rcases sign with h|h <;> subst η <;> grind
  refine ⟨gateA,gateB,lift_gate z.pr ?_⟩
  rw [Int.add_mul] at ed
  rcases sign with h|h <;> subst η <;> omega

theorem mkQ (nz : b+η*f≠0) : ∃ q, IsOdd q ∧ 2^u*q=b+η*f ∧
    2^(s-u)*d=(2^r+η)*a+q := by
  have su := z.bounded_u nz
  have sx := z.toStage.last_bound
  let q := 2^(s-u)*d-(2^r+η)*a
  have i : 2^(s-u)*d=(2^r+η)*a+q := by unfold q;omega
  refine ⟨q,?_,?_,i⟩
  · have o := oddshift z.shifted_odd (show 1≤s-u by omega) (y:=d) (f:= -q) (by omega)
    simpa only [Int.neg_neg] using o.neg
  · have ej := z.joint
    rw [show s=u+(s-u) by omega,Int.pow_add] at ej
    grind
end Low
#print axioms Low.mkQ
#print axioms Low.flat
end Safe.Seven
