import CyclicPolynomial

/-!
A direct proof of cancellation. A nonzero Laurent polynomial has an extremal
nonzero coefficient even if some of its syntactic terms cancel. From this
coefficient we recover each coefficient of either multiplier by induction.
-/

namespace RootThree.Cyclic
open Poly

def bound : Poly → Int
  | [] => 0
  | m::p => max m.s (bound p)

theorem coeff_above (p : Poly) {i : Int} (h : bound p < i) : coeff p i = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [bound] at h
    have t := ih (by omega)
    have e : m.s ≠ i := by omega
    simp only [coeff, test, Mon.test, atExp, e, ite_false, Rat.mul_zero,
      Rat.zero_add] at t ⊢
    exact t

def Earliest (v : Seq) : Prop :=
  ∃ i : Int, v i ≠ 0 ∧ ∀ j : Int, j < i → v j = 0

theorem earliest_of_poly (p : Poly) (h : seq p ≠ zero) : Earliest (seq p) := by
  have first : ∀ m : Nat, ∀ i : Int,
      i < -bound p + (m:Int) → seq p i ≠ 0 → Earliest (seq p) := by
    intro m
    induction m with
    | zero =>
      intro i hi hn
      exact False.elim (hn (coeff_above p (i := -i) (by omega)))
    | succ m ih =>
      intro i hi hn
      by_cases t : ∃ j : Int, j < i ∧ seq p j ≠ 0
      · obtain ⟨j,hj,nj⟩ := t
        exact ih j (by omega) nj
      · refine ⟨i,hn,?_⟩
        intro j hj
        by_cases z : seq p j = 0
        · exact z
        exact False.elim (t ⟨j,hj,z⟩)
  by_cases ex : ∃ i : Int, seq p i ≠ 0
  · obtain ⟨i,hi⟩ := ex
    exact first ((i + bound p).toNat + 1) i (by omega) hi
  · apply False.elim
    apply h
    funext i
    by_cases e : seq p i = 0
    · exact e
    exact False.elim (ex ⟨i,e⟩)

theorem faithful {p q : Poly} {v : Seq}
    (h : op p v = op q v) (ev : Earliest v) : Poly.Equal p q := by
  obtain ⟨j,hj,lo⟩ := ev
  let b := max (bound p) (bound q)
  have recover : ∀ d : Nat, ∀ i : Int,
      b < i+(d:Int) → coeff p i = coeff q i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      unfold b at hi
      rw [coeff_above p (by omega), coeff_above q (by omega)]
    | succ d ih =>
      intro i hi
      let w : Seq := fun k => v (j-i+k)
      have erased : test p (erase w i) = test q (erase w i) := by
        apply test_agree
        intro k hk
        by_cases e : k=i
        · exact False.elim (hk (by simp [erase,e]))
        by_cases lt : k<i
        · have z : w k = 0 := lo _ (by omega)
          exact False.elim (hk (by simp [erase,e,z]))
        exact ih k (by omega)
      have eq : test p w = test q w := congrFun h (j-i)
      rw [Poly.split p w i, Poly.split q w i, erased] at eq
      have nz : w i ≠ 0 := by unfold w; rw [show j-i+i=j by omega]; exact hj
      have t : w i * (coeff p i - coeff q i) = 0 := by grind only
      have := (Rat.mul_eq_zero.mp t).resolve_left nz
      grind only
  intro i
  exact recover ((b-i).toNat+1) i (by omega)

theorem cancel_product {p q r : Poly}
    (h : Poly.Equal (product p r) (product q r)) (hr : ¬ Poly.Equal r []) :
    Poly.Equal p q := by
  rw [eq_iff, seq_product, seq_product] at h
  rw [eq_iff, seq_nil] at hr
  exact faithful h (earliest_of_poly r hr)

theorem sum_comm (u v : Seq) : sum u v = sum v u := by
  funext i
  exact Rat.add_comm _ _

theorem equal_from_sum {a b z : Seq} (x : sum a z = zero) (y : sum b z = zero) :
    a = b := by
  funext n
  have p := congrFun x n
  have q := congrFun y n
  simp only [sum,zero] at p q
  grind only

theorem eliminate_one {p q r : Poly} {u v : Seq}
    (h₁ : sum (op q u) (op p v) = zero)
    (h₂ : sum (op r u) (op q v) = zero) :
    op q (op q u) = op p (op r u) := by
  have a := congrArg (op q) h₁
  have b := congrArg (op p) h₂
  rw [op_sum, op_zero, op_comm q p] at a
  rw [op_sum, op_zero] at b
  exact equal_from_sum a b

theorem eliminate {p q r : Poly} {u v : Seq}
    (h₁ : sum (op q u) (op p v) = zero)
    (h₂ : sum (op r u) (op q v) = zero) :
    op (product q q) (sum u v) = op (product p r) (sum u v) := by
  have a := eliminate_one h₁ h₂
  rw [sum_comm] at h₁ h₂
  have b := eliminate_one h₂ h₁
  rw [op_comm r p] at b
  rw [op_sum, op_sum, op_product, op_product, op_product, op_product, a, b]

end RootThree.Cyclic
