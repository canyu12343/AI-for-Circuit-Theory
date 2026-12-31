import RootThree

/-!
A direct Laurent polynomial interface for the final exit argument.
List order is irrelevant and repeated exponents may cancel.
-/

namespace RootThree.Cyclic
open Poly

def part (p : Poly) (z : Int) : Poly :=
  p.filter (fun m => decide (m.s % 3 = z))

def Homogeneous (p : Poly) : Prop := Poly.Equal (part p 0) p

theorem coeff_select (p : Poly) (d : Int → Bool) (i : Int) :
    coeff (p.filter (fun m => d m.s)) i = if d i then coeff p i else 0 := by
  induction p with
  | nil => simp [coeff, test]
  | cons m p ih =>
    by_cases a : m.s = i
    · by_cases b : d i = true <;>
        simp [a, b, coeff, test, Mon.test, atExp] at ih ⊢ <;>
        grind only
    · by_cases b : d m.s = true <;>
        simp [a, b, coeff, test, Mon.test, atExp, Rat.mul_zero,
          Rat.zero_add] at ih ⊢ <;> exact ih

theorem coeff_part (p : Poly) (z i : Int) :
    coeff (part p z) i = if i % 3 = z then coeff p i else 0 := by
  unfold part
  simpa using coeff_select p (fun s => decide (s%3=z)) i

theorem test_cut (p : Poly) (w : Seq) :
    test (p.filter (fun m => decide (w m.s ≠ 0))) w = test p w := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    by_cases a : w m.s = 0 <;>
      simp [a, test, Mon.test, Rat.mul_zero, Rat.zero_add] at ih ⊢ <;> rw [ih]

theorem test_agree {p q : Poly} {w : Seq}
    (h : ∀ i, w i ≠ 0 → coeff p i = coeff q i) :
    test p w = test q w := by
  let d : Int → Bool := fun i => decide (w i ≠ 0)
  have eq : Poly.Equal (p.filter (fun m => d m.s)) (q.filter (fun m => d m.s)) := by
    intro i
    rw [coeff_select, coeff_select]
    split
    · rw [h i (of_decide_eq_true (by assumption))]
    · rfl
  exact (test_cut p w).symm.trans ((eq.testEq w).trans (test_cut q w))

theorem test_append (p q : Poly) (w : Seq) :
    test (p++q) w = test p w + test q w := by
  induction p with
  | nil => simp only [List.nil_append, test, Rat.zero_add]
  | cons m p ih => simp only [List.cons_append, test, ih, Rat.add_assoc]

theorem coeff_shift (m : Mon) (p : Poly) (n : Int) :
    coeff (p.map (fun z => m*z)) n = m.r * coeff p (n-m.s) := by
  induction p with
  | nil => simp only [List.map_nil, coeff, test, Rat.mul_zero]
  | cons t p ih =>
    have e : m.s+t.s = n ↔ t.s=n-m.s := by omega
    simp only [List.map_cons, coeff, test, Mon.test, Mon.mul_r, Mon.mul_s, atExp, e] at ih ⊢
    rw [ih]
    grind only

/-- Reverse exponent indexing makes left multiplication by m exactly Mon.act. -/
def seq (p : Poly) : Seq := fun n => coeff p (-n)

def sum (v w : Seq) : Seq := fun n => v n + w n

def zero : Seq := fun _ => 0

def op (p : Poly) (v : Seq) : Seq := fun n => test p (fun i => v (n+i))

theorem eq_iff (p q : Poly) : Poly.Equal p q ↔ seq p = seq q := by
  constructor
  · intro h
    exact funext (fun i => h (-i))
  · intro h i
    have t := congrFun h (-i)
    simpa only [seq, Int.neg_neg] using t

theorem seq_nil : seq [] = zero := rfl

theorem seq_append (p q : Poly) : seq (p++q) = sum (seq p) (seq q) := by
  funext i
  exact test_append p q (atExp (-i))

theorem seq_shift (m : Mon) (p : Poly) :
    seq (p.map (fun z => m*z)) = m.act (seq p) := by
  funext i
  simp only [seq, coeff_shift, Mon.act, show -i-m.s=-(i+m.s) by omega]

theorem seq_part (p : Poly) (z n : Int) :
    seq (part p z) n = if (-n)%3 = z then seq p n else 0 := coeff_part p z (-n)

theorem op_nil (v : Seq) : op [] v = zero := rfl

theorem op_cons (m : Mon) (p : Poly) (v : Seq) :
    op (m::p) v = sum (m.act v) (op p v) := rfl

theorem sum_zero (v : Seq) : sum v zero = v := by
  funext n
  exact Rat.add_zero _

theorem act_one (v : Seq) : (1:Mon).act v = v := by
  funext n
  simp only [Mon.act, Mon.one_r, Mon.one_s, Int.add_zero, Rat.one_mul]

theorem act_zero (m : Mon) : m.act zero = zero := by
  funext n
  exact Rat.mul_zero _

theorem act_sum (m : Mon) (v w : Seq) :
    m.act (sum v w) = sum (m.act v) (m.act w) := by
  funext n
  exact Rat.mul_add _ _ _

theorem op_single (m : Mon) (v : Seq) : op [m] v = m.act v := by
  rw [op_cons, op_nil, sum_zero]

theorem op_append (p q : Poly) (v : Seq) :
    op (p++q) v = sum (op p v) (op q v) := by
  funext i
  exact test_append p q (fun j => v (i+j))

theorem op_sum (p : Poly) (v w : Seq) :
    op p (sum v w) = sum (op p v) (op p w) := by
  induction p with
  | nil =>
    simp only [op_nil]
    exact (sum_zero _).symm
  | cons m p ih =>
    rw [op_cons, act_sum, ih, op_cons, op_cons]
    funext n
    simp only [sum]
    grind only

theorem op_zero (p : Poly) : op p zero = zero := by
  induction p with
  | nil => rfl
  | cons m p ih => rw [op_cons, act_zero, ih, sum_zero]

theorem op_shift (m : Mon) (p : Poly) (v : Seq) :
    op (p.map (fun z => m*z)) v = m.act (op p v) := by
  induction p with
  | nil => rw [List.map_nil, op_nil, act_zero]
  | cons t p ih =>
    rw [List.map_cons, op_cons, ih, Mon.act_mul, op_cons, act_sum]

theorem op_act (m : Mon) (p : Poly) (v : Seq) :
    op p (m.act v) = m.act (op p v) := by
  induction p with
  | nil => rw [op_nil, op_nil, act_zero]
  | cons t p ih =>
    rw [op_cons, ih, ← Mon.act_mul, Mon.mul_comm t m, Mon.act_mul, op_cons, act_sum]

theorem op_comm (p q : Poly) (v : Seq) :
    op p (op q v) = op q (op p v) := by
  induction p with
  | nil => rw [op_nil, op_nil, op_zero]
  | cons m p ih => rw [op_cons, ih, op_cons, op_sum, op_act]

theorem seq_product (p q : Poly) : seq (product p q) = op p (seq q) := by
  unfold product
  induction p with
  | nil => rfl
  | cons m p ih => rw [List.flatMap_cons, seq_append, seq_shift, ih, op_cons]

theorem op_product (p q : Poly) (v : Seq) :
    op (product p q) v = op p (op q v) := by
  unfold product
  induction p with
  | nil => rfl
  | cons m p ih => rw [List.flatMap_cons, op_append, op_shift, ih, op_cons]

theorem single_product (m : Mon) (p : Poly) :
    product [m] p = p.map (fun z => m*z) := by
  simp [product]

end RootThree.Cyclic
