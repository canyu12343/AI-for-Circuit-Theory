import SevenWide
import USBase
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y : Int}

namespace Scene
variable (z : Scene w M J H a B C d b c η p r s)
include z
theorem first_bound (tall : 2*(M*M)≤H+J) (ng : ¬Safe.Seven.Single (b+η*J)) : r≤w-2 := by
  apply Classical.byContradiction;intro no
  have m := z.big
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

end Scene
end Safe.US
