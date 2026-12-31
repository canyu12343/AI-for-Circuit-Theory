import UZScale
namespace Safe.UZ
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}


theorem residue (r m:Nat) (sg:η=1 ∨ η= -1) :
    ∃e h:Int,(e=1 ∨ e= -1) ∧ 2^(m*r)=(2^r+η)*h+e := by
  induction m with
  | zero => exact ⟨1,0,.inl rfl,by simp⟩
  | succ m ih =>
    obtain ⟨e,h,he,eq⟩ := ih
    refine ⟨-(η*e),2^r*h+e,?_,?_⟩
    · rcases sg with z|z <;> subst η <;> omega
    rw [Nat.succ_mul,Int.pow_add,eq]
    grind

theorem negligible {N t x:Int} (pn:0<N) (eq:N*t=x) (lo:-N<x) (hi:x<N) : x=0 := by
  by_cases p:t=0
  · rw [p,Int.mul_zero] at eq;exact eq.symm
  rcases (show t≤ -1 ∨ 1≤t by omega) with h|h
  · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pn)
    rw [Int.mul_neg,Int.mul_one] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pn)
  rw [Int.mul_one] at this
  omega

namespace Span
variable (v : Span w M J H a B C d b c η p r s u f q i k)
include v

theorem coincide {t:Int} (eq:(2^r+η)*t=x-y)
    (small:-(2^i)≤y ∧ y≤2^i ∨ -(2^k)≤y ∧ y≤2^k)
    (half:-(2^r)≤2*x ∧ 2*x≤2^r) : x=y := by
  have nr := v.small
  have pr := up v.pr
  have pn : 0<2^r+η := by have:=v.sign;omega
  suffices low:-(2^r+η)<x-y ∧ x-y<2^r+η from by
    have := negligible pn eq low.1 low.2;omega
  rcases v.sign with plus|minus
  · have x1 := up (show i+1≤r by omega)
    have x2 := up (show k+1≤r by omega)
    rw [Int.pow_succ] at x1 x2
    omega
  have := v.minusI minus
  have := v.minusK minus
  have x1 := up (show i+2≤r by omega)
  have x2 := up (show k+2≤r by omega)
  have x3 := up (show 3≤r by omega)
  rw [Int.pow_add] at x1 x2
  omega

theorem forward {e t:Int} (sg:e=1 ∨ e= -1)
    (eq:q=(2^r+η)*t+e*(2^j*d)) (low:j+k<r) :
    j=0 ∧ (q=d ∨ q= -d) := by
  have h := Int.mul_le_mul_of_nonneg_left v.dBound (Int.le_of_lt (positive j))
  have hi := up (show j+k+1≤r by omega)
  rw [Int.pow_succ,Int.pow_add] at hi
  have pos := Int.mul_pos (positive j) v.sd.1
  have matchQ : 2^j*d=e*q := by
    apply v.coincide (t:=-(e*t))
    · rcases sg with u|u <;> subst e <;> grind
    · have := v.qBound
      left;rcases sg with u|u <;> subst e <;> omega
    omega
  have j0 : j=0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,ea⟩ := Safe.Dyad.even_scaled (by omega:0<j) d
    obtain ⟨_,oq⟩ := v.oddQ
    rcases sg with u|u <;> subst e <;> omega
  rw [j0,Int.pow_zero,Int.one_mul] at matchQ
  exact ⟨j0,by rcases sg with u|u <;> subst e <;> omega⟩

theorem backward {e t:Int} (sg:e=1 ∨ e= -1)
    (eq:q=(2^r+η)*t+e*(2^j*d)) (low:r≤j+k) (jr:j<r) : False := by
  have h := up (show r-j+i+1≤r by have:=v.small;omega)
  rw [Int.pow_succ,Int.pow_add] at h
  have span := abs_mult v.qBound (Int.le_of_lt (positive (r-j))) rfl
  have matchD : 2^(r-j)*q= -(η*e*d) := by
    apply v.coincide (t:=2^(r-j)*t+e*d)
    · have z := pow_prod (show r-j+j=r by omega)
      rw [eq]
      grind
    · have := v.dBound;have := v.sd.1
      right
      rcases sg with u|u <;> rcases v.sign with u'|u' <;> subst e <;> subst η <;> omega
    omega
  obtain ⟨a,ea⟩ := Safe.Dyad.even_scaled (by omega:0<r-j) q
  obtain ⟨_,od⟩ := v.sd.2.2
  rcases sg with u|u <;> rcases v.sign with u'|u' <;> subst e <;> subst η <;> omega

theorem aligned : ∃m:Nat,2≤m ∧ s-u=m*r ∧ (q=d ∨ q= -d) := by
  let m := (s-u)/r
  let j := (s-u)%r
  have div : s-u=m*r+j := by
    dsimp only [m,j];rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have jr : j<r := Nat.mod_lt _ v.pr
  obtain ⟨e,h,sg,eq⟩ := residue r m v.sign
  have step : q=(2^r+η)*(h*2^j*d-a)+e*(2^j*d) := by
    have eqD := v.eqD
    rw [div,Int.pow_add,eq] at eqD
    grind
  by_cases low:j+k<r
  · obtain ⟨e0,matchQ⟩ := v.forward sg step low
    rw [e0,Nat.add_zero] at div
    refine ⟨m,?_,div,matchQ⟩
    have := v.room;have := v.topShift
    have : 0≤m := Nat.zero_le _
    rcases (show m=0 ∨ m=1 ∨ 2≤m by omega) with h|h|h
    · rw [h,Nat.zero_mul] at div;omega
    · rw [h,Nat.one_mul] at div;omega
    exact h
  exact (v.backward sg step (by omega) jr).elim

theorem square (eq:s-u=2*r) : Star J a B C d := by
  have eq1 := v.eqD
  rw [eq,show 2*r=r+r by omega,Int.pow_add] at eq1
  have eq2 : d=q := by
    apply v.coincide (t:=a-(2^r-η)*d)
    · rcases v.sign with e|e <;> subst η <;> grind
    · exact .inl v.qBound
    have := v.dBound;have := v.sd.1
    have h := up (show k+1≤r by have:=v.small;omega)
    rw [Int.pow_succ] at h
    omega
  apply v.toSplit.star (eq2.symm ▸ v.eqQ)
  have np : 0<2^r+η := by have:=up v.pr;have:=v.sign;omega
  have eq3 : (2^r+η)*a=(2^r+η)*((2^r-η)*d) := by
    rcases v.sign with e|e <;> subst η <;> grind
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt np) eq3

end Span
end Safe.UZ
