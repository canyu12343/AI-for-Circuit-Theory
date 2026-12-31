import DtTip

namespace Fixed.Two
open Build Ratios

/-- The old and new coordinates on the exponent line differ by the
    same nonnegative translation at both indicated points. -/
def Keep (f : Nat → Nat) (i j : Nat) := ∃ d, f i+d=i ∧ f j+d=j

private theorem sign_atom (a : Shift) (p : Tip) : Atom a.n (a.weight*p.s) := by
  have b := Atom.fromShift a
  rcases p.sign with e|e
  · rwa [e,Int.mul_one]
  rw [e,Int.mul_neg,Int.mul_one]
  unfold Atom at *
  omega

private theorem lower (a : Int) {i j d : Nat} (e : j+d=i) :
    2^d*(a*2^j)=a*2^i := by
  rw [Int.mul_left_comm,← Int.pow_add,Nat.add_comm,e]

private theorem rejoin {t : Int} {a b : Shift} {p q : Tip} {f : Nat → Nat}
    (u : Positive f) (k : Keep f p.n q.n) {n : Nat}
    (e : a.weight*p.val+b.weight*q.val=2^n*t)
    (c : a.weight*p.s+b.weight*q.s=0 ∨ a.weight*2^p.n+b.weight*2^q.n=0) :
    Gate (p.move f u).val (q.move f u).val t := by
  obtain ⟨d,da,db⟩ := k
  have h : 2^d*(a.weight*2^(f p.n)+b.weight*2^(f q.n)) =
      a.weight*2^p.n+b.weight*2^q.n := by
    rw [Int.mul_add,lower a.weight da,lower b.weight db]
  simp only [Tip.val,Int.mul_add] at e
  rcases c with cc|cc
  · let r : Shift := ⟨true,d⟩
    refine ⟨r.times a,r.times b,⟨true,n⟩,?_⟩
    rw [Shift.act,Shift.act,Int.mul_assoc,Int.mul_assoc,←Int.mul_add]
    change 2^d*(a.weight*(2^(f p.n)+p.s)+b.weight*(2^(f q.n)+q.s))=2^n*t
    rw [show a.weight*(2^(f p.n)+p.s)+b.weight*(2^(f q.n)+q.s) =
        a.weight*2^(f p.n)+b.weight*2^(f q.n) by rw [Int.mul_add,Int.mul_add];omega,h]
    omega
  have z : a.weight*2^(f p.n)+b.weight*2^(f q.n)=0 := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pos d))
    rw [h,cc,Int.mul_zero]
  refine ⟨a,b,⟨true,n⟩,?_⟩
  change a.weight*(2^(f p.n)+p.s)+b.weight*(2^(f q.n)+q.s)=2^n*t
  rw [Int.mul_add,Int.mul_add]
  omega

/-- Long parental types charge one binary distance. Shrinking both
    types by the same amount preserves the assigned output. -/
theorem Tip.stable {t : Int} {w : Nat} {p q : Tip} (g : Gate p.val q.val t)
    (ask : Ask w t) (big : w+2<p.n ∨ w+2<q.n) :
    0<delta p.n q.n ∧ Binary t (delta p.n q.n) ∧
    ∀ (f : Nat → Nat) (u : Positive f), Keep f p.n q.n →
      Gate (p.move f u).val (q.move f u).val t := by
  obtain ⟨a,b,n,e⟩ := g.scalePos
  have m : Match a.n b.n p.n q.n n w (a.weight*p.s) (b.weight*q.s)
      (a.weight*2^p.n) (b.weight*2^q.n) t :=
    ⟨sign_atom a p,sign_atom b q,(Atom.fromShift a).scale p.n,
      (Atom.fromShift b).scale q.n,p.pos,q.pos,ask,by
        simpa only [Tip.val,Int.mul_add] using e⟩
  obtain ⟨z,l,bn⟩ := m.long big
  refine ⟨l,bn,fun f u k => rejoin u k e ?_⟩
  rcases z with h|h
  · exact .inl h.2
  exact .inr h.2

#print axioms Tip.stable
end Fixed.Two
