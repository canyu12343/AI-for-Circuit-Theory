import DiSums

namespace Fixed.Quad

def Straight (u v d : Nat) : Prop := d=u+v ∨ u=v+d ∨ v=u+d

def WithinGap (u d r : Nat) : Prop := u≤d+r ∧ d≤u+r

namespace Local
variable {a b c u v d : Nat} {x y z : Int}

def ActiveCase (u v d : Nat) : Prop :=
  Straight u v d ∨ (WithinGap u v 2 ∧ WithinGap v d 2 ∧ WithinGap d u 2)

theorem ActiveCase.swap (p : ActiveCase u d v) : ActiveCase u v d := by
  unfold ActiveCase Straight WithinGap at p ⊢
  omega

theorem ActiveCase.rotate (p : ActiveCase v d u) : ActiveCase u v d := by
  unfold ActiveCase Straight WithinGap at p ⊢
  omega

theorem activeTied (hu : 2<u) (hv : 2<v) (hd : 2<d) (ha : 0<a)
    (hx : Binom u x) (hy : Binom v y) (hz : Binom d z)
    (eq : x+y+2^a*z=0) : ActiveCase u v d := by
  obtain ⟨p,l,g,h,rfl⟩ := hx
  obtain ⟨q,m,t,f,rfl⟩ := hy
  by_cases cancel : l+m=0
  · have r : p+q+2^a*z=0 := by omega
    have := cancelled g t hz hd r
    left
    unfold Straight
    omega
  obtain ⟨s,n,w,k,rfl⟩ := hz
  rw [Int.mul_add] at eq
  have P := g.eight hu
  have Q := t.eight hv
  have e := w.scale a
  have S := e.eight (by omega)
  have div : (8:Int) ∣ l+m+2^a*n := by omega
  obtain ⟨ha',low⟩ := carried l m h f cancel ha div k
  have high : p+q+2^a*s=0 := by omega
  have := g.three t e high
  right
  unfold WithinGap
  omega

/-- Three active words. The common least exponent belongs to
    exactly two of the three words. No bound on the applied shifts. -/
theorem active (hu : 2<u) (hv : 2<v) (hd : 2<d)
    (hx : Placed a u x) (hy : Placed b v y) (hz : Placed c d z)
    (eq : x+y+z=0) : ActiveCase u v d := by
  obtain ⟨p,g,rfl⟩ := hx
  obtain ⟨q,h,rfl⟩ := hy
  obtain ⟨s,f,rfl⟩ := hz
  rcases tie3 (g.odd (by omega)) (h.odd (by omega)) (f.odd (by omega)) eq with
    ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩
  · exact activeTied hu hv hd (by omega) g h f e
  · exact (activeTied hu hd hv (by omega) g f h e).swap
  · exact (activeTied hv hd hu (by omega) h f g e).rotate

end Local
end Fixed.Quad
