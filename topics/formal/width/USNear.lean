import USRound
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

theorem smallDiff {v:Nat} (o:η=1 ∨ η= -1)
    (eq:2^v*d=2^r*g+η*(g-q)) (l:-2^v<g-q ∧ g-q<2^v)
    (k:-2^r<g-q ∧ g-q<2^r) : g=q := by
  rcases Nat.le_total v r with h|h
  · obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le h
    rw [hi,Int.pow_add] at eq
    have z:=pow_gap (r:=v) (x:=g-q) (y:=η*(d-2^i*g))
      (by rcases o with e|e <;> subst η <;> grind) l
    omega
  obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le h
  rw [hi,Int.pow_add] at eq
  have z:=pow_gap (r:=r) (x:=g-q) (y:=η*(2^i*d-g))
    (by rcases o with e|e <;> subst η <;> grind) k
  omega

namespace Split
variable (v : Split w M J H a B C d b c η p r s u f)
include v

theorem near (su:u≤w) (hi : cost w<s)
    (eqQ : 2^u*q=b+η*f) (ag:2^r*g=a+η*q) :
    -2^(s-p)<g-q ∧ g-q<2^(s-p) ∧ -2^r<g-q ∧ g-q<2^r := by
  have first:=v.first
  have rlo:=v.pr
  have top:=v.topShift
  have hw:=v.hw
  have scale:=v.amp
  unfold cost at hi
  have qsmall:=v.smallQ su eqQ
  have qi:=up (show w-u+1≤r-1 by omega)
  have qj:=up (show w-u+1≤s-p-1 by omega)
  have gi:=up (show w-r≤r-1 by omega)
  have gj:=up (show w-r≤s-p-1 by omega)
  have ri:=pair_half rlo
  have sj:=pair_half (show 1≤s-p by omega)
  have gbd : -(2^(w-r)+1)<g ∧ g<2^(w-r)+1 := by
    apply pmul_abs (r:=r)
    rw [Int.mul_add,pow_prod (show r+(w-r)=w by omega),Int.mul_one,←v.base,ag]
    have := positive (r-1)
    have := v.sa.1
    have := v.sa.2.1
    rcases v.sign with e|e <;> subst η <;> omega
  omega

theorem collapse (su:u≤w) (hi : cost w<s) (oq:IsOdd q)
    (eqQ : 2^u*q=b+η*f) (eqD : 2^(s-u)*d=(2^r+η)*a+q) :
    q=d ∧ a=(2^r-η)*d := by
  obtain ⟨g,ag,gd⟩:=v.numer su hi eqD
  obtain ⟨a1,a2,gb⟩:=v.near su hi eqQ ag
  have qg:=smallDiff (r:=r) (g:=g) (d:=d) v.sign (by rw [Int.mul_sub];omega) ⟨a1,a2⟩ gb
  subst g
  have e:q=d:=Isame (n:=r) (m:=s-p) oq v.sd.2.2 v.sd.1 (by omega)
  exact ⟨e,by grind⟩

end Split
end Safe.US
