import DyadicClasses

/-!
Mapping a nonzero rational gate to Gap.Gate. If the relative input shift is
positive, the signed sum is odd. If the shifts agree, the sum is even and
the shift goes on the output odd part.
-/

namespace Breakpoint.Dyadic
open RootThree Gap

theorem factor_pos {n : Int} (hn : 0<n) : 0<Gap.core n := by
  have e := (Gap.odd_eq hn).2
  have h : 0<(2:Int)^(Gap.ν n) := Int.pow_pos (by decide)
  by_cases t : 0 < Gap.core n
  · exact t
  · have y := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h)
        (show Gap.core n ≤ 0 by omega)
    omega

theorem scaled_integer {z t : Int} {d : Nat}
    (e : z = 2^d*t ∨ z = -(2^d*t)) : DyadicEq (z:Rat) (t:Rat) := by
  rcases e with r|r
  · exact ⟨(2:Rat)^d,powNat d,by rw [r,Rat.intCast_mul,cast_power]⟩
  · exact ⟨-((2:Rat)^d),neg (powNat d),by
      rw [r, Rat.intCast_neg, Rat.intCast_mul, cast_power, Rat.neg_mul]⟩

theorem relative_int {u v z : Int} {d : Nat}
    (ou : 0<u) (ov : 0<v) (hu : IsOdd u) (hv : IsOdd v)
    (e : z=u+2^d*v ∨ z=u-2^d*v) (nz : z ≠ 0) :
    ∃ t : Int, 0<t ∧ IsOdd t ∧ Gate u v t ∧ DyadicEq (z:Rat) (t:Rat) := by
  let n : Int := ↑z.natAbs
  have pos : 0<n := by unfold n; omega
  have sign : z=n ∨ z= -n := Int.natAbs_eq z
  cases d with
  | zero =>
    simp only [Int.pow_zero, Int.one_mul] at e
    obtain ⟨odd,eq⟩ := Gap.odd_eq pos
    have shift : 1 ≤ Gap.ν n := by
      by_cases s : Gap.ν n = 0
      · have p := eq
        rw [s,Int.pow_zero,Int.one_mul] at p
        obtain ⟨a,ha⟩ := hu
        obtain ⟨b,hb⟩ := hv
        obtain ⟨c,hc⟩ := odd
        omega
      · omega
    refine ⟨Gap.core n, factor_pos pos, odd, .inr (.inr ⟨Gap.ν n,shift,?_⟩),?_⟩
    · omega
    · apply scaled_integer (d:=Gap.ν n)
      omega
  | succ d =>
    have even : 0 < (2:Int)^(d+1)*v := Int.mul_pos (Int.pow_pos (by decide)) ov
    have oz : IsOdd z := by
      rcases e with p|p
      · rw [p]
        exact hu.add_even d v
      · rw [p]
        have t := hu.add_even d (-v)
        rw [Int.mul_neg, ← Int.sub_eq_add_neg] at t
        exact t
    have on : IsOdd n := by
      rcases sign with p|p
      · rw [← p]; exact oz
      · rw [show n= -z by omega]; exact oz.neg
    refine ⟨n,pos,on,.inr (.inl ⟨d+1,by omega,?_⟩),?_⟩
    · omega
    · apply scaled_integer (d:=0)
      simpa using sign

theorem relative_rat {a b : Rat} {u v : Int} (sa : SignedPower a)
    (s : Later a b) (pu : 0<u) (pv : 0<v) (ou : IsOdd u) (ov : IsOdd v)
    (nz : a*(u:Rat)+b*(v:Rat) ≠ 0) :
    ∃ t : Int, 0<t ∧ IsOdd t ∧ Gate u v t ∧ DyadicEq (a*(u:Rat)+b*(v:Rat)) (t:Rat) := by
  obtain ⟨d,h⟩ := s
  have intForm : ∃ z : Int, (z=u+2^d*v ∨ z=u-2^d*v) ∧
      a*(u:Rat)+b*(v:Rat) = a*(z:Rat) := by
    rcases h with r|r
    · refine ⟨u+2^d*v,.inl rfl,?_⟩
      rw [r,Rat.intCast_add,Rat.intCast_mul,cast_power]
      grind only
    · refine ⟨u-2^d*v,.inr rfl,?_⟩
      rw [r,Int.sub_eq_add_neg,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_mul,cast_power]
      grind only
  obtain ⟨z,ez,eq⟩ := intForm
  have zn : z ≠ 0 := by
    intro r
    exact nz (by rw [eq, r]; grind only)
  obtain ⟨t,pt,ot,gt,et⟩ := relative_int pu pv ou ov ez zn
  exact ⟨t,pt,ot,gt,by rw [eq]; exact et.scale sa⟩

theorem nonzero_gate {a b : Rat} {u v : Int}
    (sa : SignedPower a) (sb : SignedPower b)
    (pu : 0<u) (pv : 0<v) (ou : IsOdd u) (ov : IsOdd v)
    (nz : a*(u:Rat)+b*(v:Rat) ≠ 0) :
    ∃ t : Int, 0<t ∧ IsOdd t ∧ Gate u v t ∧ DyadicEq (a*(u:Rat)+b*(v:Rat)) (t:Rat) := by
  rcases compare sa sb with s|s
  · exact relative_rat sa s pu pv ou ov nz
  · rw [Rat.add_comm] at nz ⊢
    obtain ⟨t,pt,ot,gt,et⟩ := relative_rat sb s pv pu ov ou nz
    exact ⟨t,pt,ot,gt.swap,et⟩

theorem represented_gate {a b x y : Rat} {u v : Int}
    (sa : SignedPower a) (sb : SignedPower b)
    (pu : 0<u) (pv : 0<v) (ou : IsOdd u) (ov : IsOdd v)
    (hx : DyadicEq x (u:Rat)) (hy : DyadicEq y (v:Rat)) (nz : a*x+b*y ≠ 0) :
    ∃ t : Int, 0<t ∧ IsOdd t ∧ Gate u v t ∧ DyadicEq (a*x+b*y) (t:Rat) := by
  obtain ⟨c,hc,ec⟩ := hx.scale sa
  obtain ⟨d,hd,ed⟩ := hy.scale sb
  rw [ec,ed] at nz ⊢
  exact nonzero_gate hc hd pu pv ou ov nz

end Breakpoint.Dyadic

#print axioms Breakpoint.Dyadic.represented_gate
