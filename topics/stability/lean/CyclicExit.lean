import CyclicGrades

/-!
End of Section 4. The shifted input can be written explicitly as U·B.
The conclusion is coefficientwise and allows all collisions, including
the case that A or B becomes zero as a Laurent polynomial.
-/

namespace RootThree.Cyclic
open Poly

theorem inverse_fields {h k : Mon} (inv : h*k=1) :
    h.r*k.r=1 ∧ h.s+k.s=0 := by
  constructor
  · exact congrArg Mon.r inv
  · exact congrArg Mon.s inv

/-- When hk=1, (h−1)T=(h²−k)O. At every exponent missing from T and hT
the two surviving terms have identical coefficients. -/
theorem inverse_at {h k : Mon} {o : Poly} (inv : h*k=1)
    (t : Homogeneous (last h k o))
    (i : Int) (n₀ : (-i)%3 ≠ 0) (n₁ : (-(i+h.s))%3 ≠ 0) :
    h.r*h.r * seq o (i+h.s+h.s) = k.r * seq o (i+k.s) := by
  have s := (hom_iff _).mp t
  have a := s i n₀
  have b := s (i+h.s) n₁
  obtain ⟨r,e⟩ := inverse_fields inv
  simp only [last, seq_product, op_cons, op_nil, sum_zero, act_one] at a b
  simp only [sum, Mon.act] at a b
  rw [show i+h.s+k.s=i by omega] at b
  have z := congrArg (h.r * ·) b
  grind only

/-- If hk=1, the grade-zero part of O vanishes. Hence O has at most two
grades. This is the obstruction needed for the final homogeneous exit. -/
theorem inverse_missing {h k : Mon} {o : Poly} (inv : h*k=1)
    (t : Homogeneous (last h k o)) (a : h.s%3 ≠ 0) :
    Poly.Equal (part o 0) [] := by
  rw [eq_iff, seq_nil]
  by_cases s : seq (part o 0) = zero
  · exact s
  obtain ⟨r,e⟩ := inverse_fields inv
  obtain ⟨i,hi,lo⟩ := earliest_of_poly _ s
  have zi : (-i)%3=0 := by
    by_cases q : (-i)%3=0
    · exact q
    exact False.elim (hi (by rw [seq_part,ite_eq_right q]))
  rw [seq_part,ite_eq_left zi] at hi
  have lower : ∀ n : Int, n<i → (-n)%3=0 → seq o n=0 := by
    intro n h₁ h₂
    have z := lo n h₁
    rw [seq_part,ite_eq_left h₂] at z
    exact z
  have hn : h.r ≠ 0 := by grind only
  have kn : k.r ≠ 0 := by grind only
  by_cases p : 0 < h.s
  · have w := inverse_at inv t (i-h.s-h.s) (by omega) (by omega)
    rw [show i-h.s-h.s+h.s+h.s=i by omega,
        lower (i-h.s-h.s+k.s) (by omega) (by omega), Rat.mul_zero] at w
    exact False.elim (prod_ne (prod_ne hn hn) hi w)
  · have w := inverse_at inv t (i-k.s) (by omega) (by omega)
    rw [show i-k.s+k.s=i by omega,
        lower (i-k.s+h.s+h.s) (by omega) (by omega), Rat.mul_zero] at w
    exact False.elim (prod_ne kn hi w.symm)

def negative (m : Mon) : Mon := ⟨-m.r, m.s⟩

theorem opposite_rewrite {f g : Mon} (e : f.s=g.s ∧ f.r+g.r=0)
    (a b : Poly) :
    Poly.Equal (mid f g a b) (product [1,negative (f*f)] (a++b)) := by
  rw [eq_iff]
  simp only [mid, seq_product, op_cons, op_nil, sum_zero, act_one]
  funext i
  have r := e.2
  simp only [negative, sum, Mon.act, Mon.mul_r, Mon.mul_s, e.1, Int.add_assoc]
  grind only

/-- After the rewrite O=(1−f²)(A+B'), the entire grade-u component is B'. -/
theorem opposite_old {f g : Mon} {a b : Poly} (e : f.s=g.s ∧ f.r+g.r=0)
    (u : f.s%3 ≠ 0) (x : Pure 0 (seq a)) (y : Pure f.s (seq b)) :
    Poly.Equal (part (mid f g a b) (f.s%3)) b := by
  rw [eq_iff]
  have rewrite := (eq_iff _ _).mp (opposite_rewrite e a b)
  funext i
  rw [seq_part]
  split
  · rename_i hot
    rw [rewrite]
    simp only [seq_product, seq_append, op_cons, op_nil, sum_zero, act_one]
    simp only [sum, Mon.act, negative, Mon.mul_s]
    rw [x i (by omega), x (i+(f.s+f.s)) (by omega), y (i+(f.s+f.s)) (by omega)]
    grind only
  · rename_i cold
    exact (y i cold).symm

theorem zero_part_of_zero {o : Poly} (s : seq o=zero) (z : Int) :
    Poly.Equal (part o z) [] := by
  rw [eq_iff, seq_nil]
  funext i
  rw [seq_part,s]
  simp [zero]

/-- Full dichotomy, including the actual rewrite and an exact old component. -/
theorem exit_strong {f g h k : Mon} {a b : Poly}
    (hf : UnitThree f.r) (hg : UnitThree g.r)
    (hh : UnitThree h.r) (hk : UnitThree k.r)
    (d : Grades f g h k) (x : Pure 0 (seq a)) (y : Pure f.s (seq b))
    (t : Homogeneous (last h k (mid f g a b))) :
    Poly.Equal (part (mid f g a b) 0) [] ∨
      ((f.s=g.s ∧ f.r+g.r=0) ∧
        Poly.Equal (mid f g a b) (product [1,negative (f*f)] (a++b)) ∧
        Poly.Equal (part (mid f g a b) (f.s%3)) b) := by
  by_cases z : seq (mid f g a b) = zero
  · exact .inl (zero_part_of_zero z 0)
  have p := exit_identity d x y t z
  have u := d.1
  have v := d.2.1
  have w := d.2.2.1
  rcases p.vanishes.rigidity hf hg hh hk u (by omega) (by omega) with e|inv
  · exact .inr ⟨e,opposite_rewrite e a b,opposite_old e u x y⟩
  · exact .inl (inverse_missing inv t (by omega))

/-- The exact four-helper endpoint in terms of the original f,g,h,k,U,A,B.
No nonvanishing assumption is needed on A or B. The class of U·B is free.
All grades are represented by their integer residues in {0,1,2}. -/
theorem exit {f g h k u : Mon} {a b : Poly}
    (hf : SignedPower f.r) (hg : SignedPower g.r)
    (hh : SignedPower h.r) (hk : SignedPower k.r)
    (d : Grades f g h k) (du : u.s%3=f.s%3)
    (x : Homogeneous a) (y : Homogeneous b)
    (t : Homogeneous (product [1,h,k] (product [1,g]
      (product [1,f] (a ++ product [u] b))))) :
    Poly.Equal (part (product [1,g] (product [1,f] (a ++ product [u] b))) 0) [] ∨
    Poly.Equal (part (product [1,g] (product [1,f] (a ++ product [u] b))) (f.s%3))
      (product [u] b) := by
  have y₁ : Pure f.s (seq (product [u] b)) := by
    rw [seq_product,op_single]
    exact ((hom_iff _).mp y).mono u (by omega)
  have e := exit_strong hf.unit hg.unit hh.unit hk.unit d ((hom_iff _).mp x) y₁ t
  exact e.imp id (fun h => h.2.2)

theorem no_three_new {f g h k u : Mon} {a b : Poly}
    (hf : SignedPower f.r) (hg : SignedPower g.r)
    (hh : SignedPower h.r) (hk : SignedPower k.r)
    (d : Grades f g h k) (du : u.s%3=f.s%3)
    (x : Homogeneous a) (y : Homogeneous b)
    (t : Homogeneous (last h k (mid f g a (product [u] b))))
    (present : ¬Poly.Equal (part (mid f g a (product [u] b)) 0) [])
    (fresh : ¬Poly.Equal (part (mid f g a (product [u] b)) (f.s%3)) (product [u] b)) :
    False :=
  (exit hf hg hh hk d du x y t).elim present fresh

end RootThree.Cyclic

#print axioms RootThree.Cyclic.exit_strong
#print axioms RootThree.Cyclic.exit
#print axioms RootThree.Cyclic.no_three_new
