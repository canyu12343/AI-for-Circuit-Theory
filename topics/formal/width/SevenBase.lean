import SevenData
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u : Nat} {M J H a B C d b c η x y f g : Int}

theorem positive_pow (w : Nat) : (0:Int)<2^w := positive w

theorem pow_prod {m n k : Nat} (h : m+n=k) :
    (2:Int)^m*2^n=2^k := by rw [←Int.pow_add,h]

theorem pow_cancel {x y : Int} {n : Nat} (e : 2^n*x=2^n*y) : x=y :=
  (Int.mul_eq_mul_left_iff (by have := positive n;omega : (2:Int)^n≠0)).mp e

theorem oddshift (hx : Gap.IsOdd x) (hu : 1≤u) (e : x=2^u*y+f) : Gap.IsOdd f := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
  rw [hv,Int.pow_add,Int.pow_one] at e
  exact ⟨l-2^v*y,by grind⟩

theorem odddiff {x y : Int} (ox : IsOdd x) (oy : IsOdd y) (sg : η=1 ∨ η= -1) :
    ∃ t, x+η*y=2*t := by
  obtain ⟨u,hu⟩ := ox
  obtain ⟨v,hv⟩ := oy
  rcases sg with e|e <;> rw [e] <;> exact ⟨(x+η*y)/2,by rw [e];omega⟩

theorem unit_odd {x : Int} (ox : IsOdd x) (sg : η=1 ∨ η= -1) : IsOdd (η*x) := by
  rcases sg with e|e
  · rwa [e,Int.one_mul]
  rw [e,Int.neg_one_mul]
  exact ox.neg

theorem plus_odd (ox : IsOdd x) (oy : IsOdd y) (sg : η=1 ∨ η= -1)
    (pos : 0<x+η*y) : ∃ n : Nat, ∃ g : Int,
      1≤n ∧ 0<g ∧ IsOdd g ∧ x+η*y=2^n*g := by
  obtain ⟨t,ht⟩ := odddiff ox oy sg
  obtain ⟨n,g,dg⟩ := decomp t
  obtain ⟨og,eq⟩ := dg (by omega)
  have pg : 0<g := by
    apply Classical.byContradiction;intro no
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (positive n))
      (by omega : g≤0)
    omega
  exact ⟨n+1,g,by omega,pg,og,by rw [Int.pow_succ];grind⟩

theorem signed_odd {B b : Int} (s : Signed b B) (ob : IsOdd B) : IsOdd b := by
  rcases s with e|e
  · exact e.symm ▸ ob
  exact e.symm ▸ ob.neg

theorem tiny_mult {x y : Int} (abs : -3*2^u<x ∧ x<3*2^u)
    (nz : x≠0) (mul : x=2^u*y) : Single x := by
  have pos := positive u
  have a : -3<y := by
    apply Classical.byContradiction;intro n
    have := Int.mul_le_mul_of_nonneg_left (by omega : y≤-3) (Int.le_of_lt pos)
    omega
  have b : y<3 := by
    apply Classical.byContradiction;intro n
    have := Int.mul_le_mul_of_nonneg_left (by omega : 3≤y) (Int.le_of_lt pos)
    omega
  have n : y≠0 := by intro e;rw [e,Int.mul_zero] at mul;omega
  rcases (show y=1 ∨ y= -1 ∨ y=2 ∨ y= -2 by omega) with e|e|e|e
  · exact ⟨u,.inl (by rw [mul,e,Int.mul_one])⟩
  · exact ⟨u,.inr (by rw [mul,e];omega)⟩
  · exact ⟨u+1,.inl (by rw [Int.pow_succ,mul,e])⟩
  exact ⟨u+1,.inr (by rw [Int.pow_succ,mul,e];omega)⟩

namespace Stage
variable (z : Stage w M J H a B C d b c η p r s)
include z

theorem big : 512≤M := by rw [z.base];exact up z.hw

theorem tall : 4*(M*M)≤H := by
  have hw:=z.hw
  have flag := up (show 2+(w+w)≤3*w-7 by omega)
  rw [Int.pow_add,Int.pow_add,←z.base] at flag
  exact Int.le_trans flag z.high

theorem scale_bound : 2*w-6≤p := by
  have hw:=z.hw
  have sz := up (show w≤2*w-7 by omega)
  rw [←z.base] at sz
  have high := z.high
  rw [show 3*w-7=2*w-7+w by omega,Int.pow_add,←z.base] at high
  apply Classical.byContradiction;intro no
  have l := Int.mul_le_mul_of_nonneg_right (up (show p≤2*w-7 by omega))
    (Int.le_of_lt z.sa.1)
  have la := z.sa.2.1
  have k := Int.mul_le_mul_of_nonneg_left (by omega : a≤M-1)
    (Int.le_of_lt (positive (2*w-7)))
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

#print axioms Stage.first_bound
end Safe.Seven
