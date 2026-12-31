import CyclicExit

/-!
A strengthening for the actual setting, where both incoming anchors are
nonzero. If g=−f, the coefficient at twice the exponent of f in P forces
one of hk=1, k=f², or hf²=1. This excludes even the case in which there
is no freshness assumption on the other components of O.
-/

namespace RootThree.Cyclic
open Poly

theorem opposite_formula {f g h k : Mon} (p : Vanishes f g h k)
    (e : f.s=g.s ∧ f.r+g.r=0) (w : Seq) :
    h.r*h.r*w (h.s+h.s) +
      (f.r*f.r*k.r)*(f.r*f.r*k.r)*w (f.s+f.s+f.s+f.s+k.s+k.s) +
      f.r*f.r*w (f.s+f.s)
      = f.r*f.r*h.r*k.r*w (f.s+f.s+h.s+k.s) +
        k.r*w k.s + f.r*f.r*f.r*f.r*h.r*w (f.s+f.s+f.s+f.s+h.s) := by
  have er : g.r = -f.r := by have := e.2; grind only
  have a := p w
  simp only [expanded, Mon.test, Mon.mul_r, Mon.mul_s, e.1.symm, er,
    Int.add_left_comm, Int.add_comm] at a ⊢
  grind only

theorem square_at_nonnegative (x : Rat) (i j : Int) :
    0 ≤ x*x*atExp i j := by
  have h := square_nonnegative x
  unfold atExp
  split <;> grind only

theorem opposite_collision {f g h k : Mon} (p : Vanishes f g h k)
    (hf : f.r ≠ 0) (e : f.s=g.s ∧ f.r+g.r=0) :
    h.s+k.s=0 ∨ k.s=f.s+f.s ∨ h.s+(f.s+f.s)=0 := by
  by_cases a : h.s+k.s=0
  · exact .inl a
  by_cases b : k.s=f.s+f.s
  · exact .inr (.inl b)
  by_cases c : h.s+(f.s+f.s)=0
  · exact .inr (.inr c)
  have q := opposite_formula p e (atExp (f.s+f.s))
  have x := square_at_nonnegative h.r (f.s+f.s) (h.s+h.s)
  have y := square_at_nonnegative (f.r*f.r*k.r) (f.s+f.s) (f.s+f.s+f.s+f.s+k.s+k.s)
  have z := Rat.lt_of_le_of_ne (square_nonnegative f.r) (Ne.symm (prod_ne hf hf))
  have t : atExp (f.s+f.s) (f.s+f.s)=1 := ite_eq_left rfl
  have u : atExp (f.s+f.s) (f.s+f.s+h.s+k.s)=0 := ite_eq_right (by omega)
  have v : atExp (f.s+f.s) k.s=0 := ite_eq_right b
  have r : atExp (f.s+f.s) (f.s+f.s+f.s+f.s+h.s)=0 := ite_eq_right (by omega)
  rw [t,u,v,r] at q
  grind only

theorem square_of_neg (f : Mon) (hf : UnitThree f.r) : PowerOfNeg f (f*f) := by
  refine ⟨2,by rw [Mon.mul_s]; omega,?_⟩
  rw [Mon.mul_r,show (2:Int)=1+1 by omega, Rat.zpow_add_one hf.neg.ne, Rat.zpow_one]
  grind only

theorem same_power {f h k : Mon} (a : f.s ≠ 0) (u : PowerOfNeg f h)
    (v : PowerOfNeg f k) (e : h.s=k.s) : h=k := by
  obtain ⟨m,em,pm⟩ := u
  obtain ⟨n,en,pn⟩ := v
  have eq : m=n := Int.eq_of_mul_eq_mul_left a (by rw [← em, ← en,e])
  have er : h.r=k.r := by rw [pm,pn,eq]
  cases h
  cases k
  simp only [Mon.mk.injEq]
  exact ⟨er,e⟩

theorem classify {f g h k : Mon}
    (p : Identity f g h k) (hf : UnitThree f.r) (hg : UnitThree g.r)
    (hh : UnitThree h.r) (hk : UnitThree k.r) (d : Grades f g h k) :
    h*k=1 ∨ ((f.s=g.s ∧ f.r+g.r=0) ∧ (k=f*f ∨ h*(f*f)=1)) := by
  obtain ⟨a,b,c,_⟩ := d
  have ns : f.s ≠ 0 := by omega
  have v := p.vanishes
  rcases v.rigidity hf hg hh hk a (by omega) (by omega) with e|inv
  · obtain ⟨ph,pk⟩ := v.powers hf hg hh hk a
    rcases opposite_collision v hf.ne e with s|s|s
    · exact .inl (ph.inverse pk hf ns s)
    · exact .inr ⟨e,.inl (same_power ns pk (square_of_neg f hf) s)⟩
    · exact .inr ⟨e,.inr (ph.inverse (square_of_neg f hf) hf ns s)⟩
  · exact .inl inv

theorem missing_r0 {f g h k : Mon} (e : f.s=g.s ∧ f.r+g.r=0)
    (inv : h*(f*f)=1) (v : Seq) : op (R0 f g h k) v=zero := by
  obtain ⟨r,t⟩ := inverse_fields inv
  rw [Mon.mul_s] at t
  rw [Mon.mul_r] at r
  have er : g.r = -f.r := by have := e.2; grind only
  simp only [R0, op_cons, op_nil, sum_zero, act_one]
  funext i
  simp only [sum, zero, Mon.act, Mon.mul_r, Mon.mul_s, er, e.1.symm,
    show i+(f.s+f.s+h.s)=i by omega]
  grind only

theorem missing_r2 {f g h k : Mon} (e : f.s=g.s ∧ f.r+g.r=0)
    (sq : k=f*f) (v : Seq) : op (R2 f g h k) v=zero := by
  have er : g.r = -f.r := by have := e.2; grind only
  simp only [R2, op_cons, op_nil, sum_zero]
  funext i
  simp only [sum, zero, Mon.act, Mon.mul_r, Mon.mul_s, er, e.1.symm, sq]
  grind only

theorem zero_operator {r a : Poly} (nz : seq a ≠ zero) (h : op r (seq a) = zero)
    (v : Seq) : op r v = zero := by
  have e : Poly.Equal r [] := faithful h (earliest_of_poly a nz)
  exact funext (fun n => e.testEq (fun i => v (n+i)))

theorem last_nonzero {f g h k : Mon} {o : Poly}
    (d : Grades f g h k) (nz : seq o ≠ zero) : seq (last h k o) ≠ zero := by
  intro e
  rw [last,seq_product] at e
  have t : Poly.Equal [1,h,k] [] := faithful e (earliest_of_poly o nz)
  have q := t 0
  obtain ⟨u,_,v,w⟩ := d
  have hn : h.s ≠ 0 := by omega
  have kn : k.s ≠ 0 := by omega
  simp only [coeff, test, Mon.test, atExp, Mon.one_s, Mon.one_r,
    hn, kn, ite_true, ite_false] at q
  grind only

theorem force_first {p q r : Poly} {a b : Poly} (nz : seq a ≠ zero)
    (h₁ : sum (op q (seq a)) (op p (seq b))=zero)
    (h₂ : sum (op r (seq a)) (op q (seq b))=zero)
    (hp : ∀ v : Seq, op p v=zero) :
    ∀ v : Seq, op r v=zero := by
  rw [hp, sum_zero] at h₁
  rw [zero_operator nz h₁, sum_zero] at h₂
  exact zero_operator nz h₂

theorem missing_forces_zero {f g h k : Mon} {a b : Poly}
    (d : Grades f g h k) (x : Pure 0 (seq a)) (y : Pure f.s (seq b))
    (t : Homogeneous (last h k (mid f g a b)))
    (na : seq a ≠ zero) (nb : seq b ≠ zero)
    (e : (∀ v, op (R0 f g h k) v=zero) ∨ (∀ v, op (R2 f g h k) v=zero)) :
    seq (last h k (mid f g a b)) = zero := by
  obtain ⟨s,u⟩ := homogeneous_forces d x y t
  rw [expand_exit,s,u]
  rcases e with z|z
  · have r := force_first na s u z
    rw [r,z,sum_zero,sum_zero]
  · rw [sum_comm] at s u
    have p := force_first nb u s z
    rw [z,p,sum_zero,sum_zero]

theorem first_component_missing {f g h k : Mon} {a b : Poly}
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (hh : UnitThree h.r) (hk : UnitThree k.r)
    (d : Grades f g h k) (x : Pure 0 (seq a)) (y : Pure f.s (seq b))
    (na : seq a ≠ zero) (nb : seq b ≠ zero)
    (t : Homogeneous (last h k (mid f g a b))) :
    Poly.Equal (part (mid f g a b) 0) [] := by
  by_cases z : seq (mid f g a b)=zero
  · exact zero_part_of_zero z 0
  have p := exit_identity d x y t z
  rcases classify p hf hg hh hk d with inv|⟨e,sq|sq⟩
  · have v := d.2.2.1
    have u := d.1
    exact inverse_missing inv t (by omega)
  · have eq := missing_forces_zero d x y t na nb (.inr (missing_r2 e sq))
    exact False.elim (last_nonzero d z eq)
  · have eq := missing_forces_zero d x y t na nb (.inl (missing_r0 e sq))
    exact False.elim (last_nonzero d z eq)

theorem shifted_nonzero {u : Mon} {b : Poly} (hu : u.r ≠ 0)
    (nb : ¬Poly.Equal b []) : seq (product [u] b) ≠ zero := by
  rw [seq_product,op_single]
  rw [eq_iff,seq_nil] at nb
  intro q
  apply nb
  funext i
  have z := congrFun q (i-u.s)
  simp only [Mon.act, zero, show i-u.s+u.s=i by omega] at z
  exact (Rat.mul_eq_zero.mp z).resolve_left hu

/-- Strengthened endpoint: for two nonzero anchors even the old-class
exception can be omitted. The grade-zero component must vanish. -/
theorem exit_missing {f g h k u : Mon} {a b : Poly}
    (hf : SignedPower f.r) (hg : SignedPower g.r)
    (hh : SignedPower h.r) (hk : SignedPower k.r)
    (d : Grades f g h k) (du : u.s%3=f.s%3)
    (x : Homogeneous a) (y : Homogeneous b)
    (hu : u.r ≠ 0) (na : ¬Poly.Equal a []) (nb : ¬Poly.Equal b [])
    (t : Homogeneous (product [1,h,k] (product [1,g]
      (product [1,f] (a ++ product [u] b))))) :
    Poly.Equal (part (product [1,g] (product [1,f] (a ++ product [u] b))) 0) [] := by
  have y₁ : Pure f.s (seq (product [u] b)) := by
    rw [seq_product,op_single]
    exact ((hom_iff _).mp y).mono u (by omega)
  rw [eq_iff,seq_nil] at na
  exact first_component_missing hf.unit hg.unit hh.unit hk.unit d ((hom_iff _).mp x) y₁
    na (shifted_nonzero hu nb) t

end RootThree.Cyclic

#print axioms RootThree.Cyclic.classify
#print axioms RootThree.Cyclic.exit_missing
