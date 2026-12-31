import PeakData
import SevenWide
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

namespace Stage
variable (z : Stage w M J H a B C d b c η p r s)
include z

theorem midHigh : 2^(3*w-8)≤H := Int.le_trans (mid_limit z.hw) (Int.le_of_lt z.high)
theorem big : 16384≤M := by rw [z.base];exact up z.hw

theorem tall : 64*(M*M)≤H := by
  have hw:=z.hw
  have flag := up (show 6+(w+w)≤3*w-8 by omega)
  rw [Int.pow_add,Int.pow_add,←z.base] at flag
  exact Int.le_trans flag z.midHigh

theorem scale_bound : 2*w-7≤p := by
  have hw:=z.hw
  have sz := up (show w≤2*w-8 by omega)
  rw [←z.base] at sz
  have high := z.midHigh
  rw [show 3*w-8=2*w-8+w by omega,Int.pow_add,←z.base] at high
  apply Classical.byContradiction;intro no
  have l := Int.mul_le_mul_of_nonneg_right (up (show p≤2*w-8 by omega))
    (Int.le_of_lt z.sa.1)
  have la := z.sa.2.1
  have k := Int.mul_le_mul_of_nonneg_left (by omega : a≤M-1)
    (Int.le_of_lt (positive (2*w-8)))
  rw [Int.mul_sub,Int.mul_one] at k
  have := (z.sb'.bounds z.sb).2
  have := z.eq1
  omega

theorem last_bound : w<s := by
  have m := z.big
  have h := z.tall
  have b := large_sq (show 8≤M by omega)
  have pj := z.mid
  have j := Int.mul_le_mul_of_nonneg_right (up z.pr) (show 0≤J by omega)
  have := z.eq2
  have := (z.sc'.bounds z.sc).1
  have := z.eq3
  have sd := z.sd.2.1
  apply Classical.byContradiction;intro no
  have sl := up (show s≤w by omega)
  rw [←z.base] at sl
  have f := Int.mul_le_mul_of_nonneg_right sl (Int.le_of_lt z.sd.1)
  have f' := Int.mul_le_mul_of_nonneg_left (show d≤M by omega) (show 0≤M by omega)
  rcases z.sign with e|e <;> subst η <;> omega

theorem first_bound (ng : ¬Single (b+η*J)) : r≤w-2 := by
  apply Classical.byContradiction;intro no
  have m := z.big
  have h := z.tall
  have sq := large_sq (show 8≤M by omega)
  have hw := z.hw
  have mj := z.mid
  have rlo := up (show w≤r+1 by omega)
  rw [Int.pow_succ,←z.base] at rlo
  have jhi := Int.mul_le_mul_of_nonneg_right rlo (show 0≤J by omega)
  rw [Int.mul_right_comm (2^r)] at jhi
  have lo := Int.mul_le_mul_of_nonneg_right (by omega : 64≤M) (show 0≤J by omega)
  have e := z.eq2
  have c1 := (z.sc'.bounds z.sc).1
  have bnd : (J+M)*M<3*(H-J) := by rw [Int.add_mul,Int.mul_comm J];omega
  have bs := z.sb'.bounds z.sb
  have e1 := z.eq1
  have e3 := z.eq3
  have p1 := z.sa.2.1
  have s1 := z.sd.2.1
  have hp := Int.mul_le_mul_of_nonneg_left (show a≤M by omega) (Int.le_of_lt (positive p))
  have hs := Int.mul_le_mul_of_nonneg_left (show d≤M by omega) (Int.le_of_lt (positive s))
  have gap {u : Nat} (bound : H-J≤2^u*M) : J+M<3*(2:Int)^u := by
    apply Classical.byContradiction;intro bad
    have := Int.mul_le_mul_of_nonneg_right (by omega : 3*(2:Int)^u≤J+M) (by omega : 0≤M)
    rw [Int.mul_assoc] at this
    omega
  have gz : 0≠b+η*J := by rcases z.sign with sg|sg <;> subst η <;> omega
  apply ng
  rcases Nat.le_total p s with ps|sp
  · have i : H-J≤2^p*M := by omega
    have sz := gap i
    have lo' : -3*2^p<b+η*J ∧ b+η*J<3*2^p := by
      rcases z.sign with sg|sg <;> subst η <;> omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ps
    rw [ht,Int.pow_add] at e3
    exact tiny_mult (y:=2^t*d-a) lo' (Ne.symm gz) (by grind)
  have i : H-J≤2^s*M := by rcases z.sign with sg|sg <;> subst η <;> omega
  have sz := gap i
  have lo' : -3*2^s<b+η*J ∧ b+η*J<3*2^s := by
    rcases z.sign with sg|sg <;> subst η <;> omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le sp
  rw [ht,Int.pow_add] at e1
  exact tiny_mult (y:=d-2^t*a) lo' (Ne.symm gz) (by grind)
end Stage


structure Low (w : Nat) (M J H a B C d b c η : Int) (p r s u : Nat) (f : Int)
    : Prop extends Stage w M J H a B C d b c η p r s where
  topShift : r≤w-2
  first : p=r+u
  ulim : w-5≤u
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

#print axioms Stage.first_bound
#print axioms Low.mkQ
#print axioms Low.flat
end Safe.Peak
