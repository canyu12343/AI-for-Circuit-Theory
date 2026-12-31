import SevenLow
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

abbrev K (h : Nat) : Int := 2^(6-h)
abbrev D (h i : Nat) : Int := 2^(6-h-i)
abbrev W (w h : Nat) : Int := 2^(w-(6-h))

structure Case (w : Nat) (M J H a B C d b c η : Int) (p r s u : Nat) (f : Int)
    (h i : Nat) (q : Int) : Prop extends Low w M J H a B C d b c η p r s u f where
  hh : h+r=w
  ii : i+u=w
  hlo : 2≤h
  hi : h+i≤6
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

theorem qSmall : -16≤q ∧ q≤16 := by
  have := z.hi
  have := z.hlo
  have := up (show i≤4 by omega)
  have := z.qAbs
  omega

theorem large_a : 2^(3*w-7-p)<a := by
  have := z.hw
  have := z.ii
  have := z.hh
  have := z.hlo
  have := z.first
  have := z.scale_bound
  have threshold : 1≤3*w-7-p := by omega
  have bound : 2^(3*w-7-p)≤a := by
    apply Classical.byContradiction;intro no
    have c := Int.mul_le_mul_of_nonneg_left (by omega : a≤2^(3*w-7-p)-1)
      (Int.le_of_lt (positive p))
    rw [Int.mul_sub,pow_prod (show p+(3*w-7-p)=3*w-7 by omega),Int.mul_one] at c
    have pm := up (show w≤p by omega)
    rw [←z.base] at pm
    have := z.eq1
    have := z.high
    have := (z.sb'.bounds z.sb).2
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le threshold
  obtain ⟨v,hv⟩ := z.sa.2.2
  rw [hk,Int.pow_add,Int.pow_one] at bound ⊢
  omega

theorem aBig : 16<a := by
  have := z.hw
  have := z.ii
  have := z.hh
  have := z.hlo
  have := z.first
  have := up (show 4≤3*w-7-p by omega)
  have := z.large_a
  omega

theorem above : 2^(w-1)<D h i*a := by
  have := z.hw
  have := z.ii
  have := z.hh
  have := z.hlo
  have := z.hi
  have := z.first
  have k := Int.mul_lt_mul_of_pos_left z.large_a (positive (6-h-i))
  rw [pow_prod (show 6-h-i+(3*w-7-p)=w-1 by omega)] at k
  exact k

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
#print axioms Stage.cases
#print axioms Case.above
#print axioms Case.eqG
end Safe.Seven
