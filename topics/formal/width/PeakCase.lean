import PeakSetup
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

abbrev K (h : Nat) : Int := 2^(7-h)
abbrev D (h i : Nat) : Int := 2^(7-h-i)
abbrev W (w h : Nat) : Int := 2^(w-(7-h))

structure Case (w : Nat) (M J H a B C d b c η : Int) (p r s u : Nat) (f : Int)
    (h i : Nat) (q : Int) : Prop extends Low w M J H a B C d b c η p r s u f where
  hh : h+r=w
  ii : i+u=w
  hlo : 2≤h
  hi : h+i≤7
  oddQ : IsOdd q
  eqQ : 2^u*q=b+η*f
  eqD : 2^(s-u)*d=(2^r+η)*a+q
  noRoot : ¬Single (b+η*J)
  noF : ¬Single (b-c)

theorem Stage.cases (z : Stage w M J H a B C d b c η p r s) :
    Single (b-c) ∨ Single (b+η*J) ∨
    (Gate a B J ∧ Gate B B C ∧ Gate a a d) ∨
    ∃ u f h i q, Case w M J H a B C d b c η p r s u f h i q := by
  by_cases ng : Single (b-c)
  · exact .inl ng
  right
  by_cases nj : Single (b+η*J)
  · exact .inl nj
  right
  obtain ⟨u,f,z'⟩ := z.split nj
  by_cases nz : b+η*f=0
  · exact .inl (z'.flat nz)
  right
  obtain ⟨q,oq,eqQ,eqD⟩ := z'.mkQ nz
  have := z.hw
  have := z'.topShift
  have := z'.bounded_u nz
  have := z'.first
  have := z.scale_bound
  exact ⟨u,f,w-r,w-u,q,z',by omega,by omega,by omega,by omega,oq,eqQ,eqD,nj,ng⟩

theorem odd_nonunit (ox : IsOdd x) (nu : x≠1 ∧ x≠-1) : x≤-3 ∨ 3≤x := by
  obtain ⟨_,_⟩ := ox
  omega

namespace Case
variable (z : Case w M J H a B C d b c η p r s u f h i q)
include z
theorem fAbs : -(2^(h+1))<f ∧ f<2^(h+1) := by
  apply pmul_abs (r:=r)
  rw [pow_prod (show r+(h+1)=w+1 by have := z.hh;omega),Int.pow_succ,←z.base,z.eqF]
  have := z.sb'.bounds z.sb
  have := z.sc'.bounds z.sc
  omega

theorem fNon : f≤-3 ∨ 3≤f := by
  apply odd_nonunit z.oddF
  have e := z.eqF
  have n := z.noF
  constructor
  · intro t;apply n;exact ⟨r,.inl (by rw [t,Int.mul_one] at e;omega)⟩
  intro t;apply n;exact ⟨r,.inr (by rw [t] at e;omega)⟩

theorem qAbs : -(2^i)≤q ∧ q≤2^i := by
  have hi := z.hi
  have hh := z.ii
  have hu := z.ulim
  have hw := z.hw
  have l := up (show h+1≤u by omega)
  have m := pow_prod (show u+i=w by omega)
  rw [←z.base] at m
  have n : 2^u*(2^i+1)=M+2^u := by rw [Int.mul_add,m,Int.mul_one]
  have t : -(2^u*(2^i+1))<2^u*q ∧ 2^u*q<2^u*(2^i+1) := by
    rw [n,z.eqQ]
    have := z.sb'.bounds z.sb
    have := z.fAbs
    rcases z.sign with e|e <;> subst η <;> omega
  have := pmul_abs t
  omega

theorem qSmall : -32≤q ∧ q≤32 := by
  have := z.hi
  have := z.hlo
  have := up (show i≤5 by omega)
  have := z.qAbs
  omega

theorem peakEq : H=2^(2*w-7)*(D h i*a)+b := by
  have := z.hw
  have := z.hh
  have := z.ii
  have := z.hi
  have := z.first
  unfold D
  rw [←Int.mul_assoc,pow_prod (show 2*w-7+(7-h-i)=p by omega)]
  exact z.eq1

theorem peakLo : 31*2^(w-5)+4≤D h i*a := by
  apply Classical.byContradiction;intro no
  have := z.hw
  have t := Int.mul_le_mul_of_nonneg_left (by omega : D h i*a≤31*2^(w-5)+4-1)
    (Int.le_of_lt (positive (2*w-7)))
  rw [Int.mul_sub,Int.mul_one] at t
  have sz := up (show 1+w≤2*w-7 by omega)
  rw [Int.pow_add,Int.pow_one,←z.base] at sz
  have hi := z.high
  unfold limit at hi
  rw [←z.base] at hi
  have := z.peakEq
  have := z.sb'.bounds z.sb
  omega

theorem peakHi (below : H<2^(3*w-7)) : D h i*a≤M := by
  apply Classical.byContradiction;intro no
  have hw := z.hw
  have t := Int.mul_le_mul_of_nonneg_left (by omega : M+1≤D h i*a)
    (Int.le_of_lt (positive (2*w-7)))
  rw [Int.mul_add,Int.mul_one,z.base,pow_prod (show 2*w-7+w=3*w-7 by omega)] at t
  have sz := up (show w≤2*w-7 by omega)
  rw [←z.base] at sz
  have := z.peakEq
  have := z.sb'.bounds z.sb
  omega

theorem above : 2^(w-1)<D h i*a := by
  have := z.hw
  have := z.peakLo
  have := positive (w-5)
  rw [show (2:Int)^(w-1)=16*2^(w-5) from (pow_prod (m:=4) (by omega)).symm]
  omega

theorem aBig : 256<a := by
  have := z.hw
  have := z.hlo
  have k : D h i≤32 := up (show 7-h-i≤5 by omega)
  have t := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt z.sa.1)
  have := z.above
  have := up (show 13≤w-1 by omega)
  omega

theorem eqW : W w h*K h=M := by
  have := z.hw
  have := z.hlo
  rw [z.base];exact pow_prod (by omega)

theorem eqR : D h i*2^i=K h := by
  have := z.hi
  exact pow_prod (by omega)

theorem eqU : W w h*D h i=2^u := by
  have := z.hw
  have := z.hi
  have := z.ii
  exact pow_prod (by omega)

theorem eqG : ∃ τ g, 1≤τ ∧ 3≤g ∧ IsOdd g ∧ a+η*q=2^τ*g := by
  have pa : 0<a+η*q := by
    have := z.aBig
    have := z.qSmall
    rcases z.sign with e|e <;> subst η <;> omega
  obtain ⟨τ,g,ht,pg,og,eg⟩ := plus_odd z.sa.2.2 z.oddQ z.sign pa
  refine ⟨τ,g,ht,?_,og,eg⟩
  have gn : g≠1 := by
    intro e
    rw [e,Int.mul_one] at eg
    apply z.noRoot
    refine ⟨u+τ,?_⟩
    rw [Int.pow_add,←eg]
    have := z.eqJ
    have := z.eqQ
    rcases z.sign with v|v <;> subst η
    · left;grind
    right;grind
  have := odd_nonunit og ⟨gn,by omega⟩
  omega

end Case

#print axioms Case.peakLo
#print axioms Case.peakHi
#print axioms Case.eqG
end Safe.Peak
