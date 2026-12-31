/-!
Exact rational potential method for A02 (binary-08.typ / binary-09.typ §3.2).

All inequalities are proved in exact integer/rational arithmetic (no `Real`,
no gaps, no extra assumptions). The chord argument enforces one common
probability law on the next representation across all tests simultaneously,
with all future bounds `b_j` predetermined before round 1.
-/
namespace FanIn.Binary
noncomputable section

/-- Exact rational number with positive denominator. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofNat (n : Nat) : Q := ⟨n, 1, by omega⟩
def mkQ (z : Int) (d : Nat) (hd : 0 < d) : Q := ⟨z, d, hd⟩

def zero : Q := ofNat 0
def one : Q := ofNat 1

def le (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : Q) : Prop := x.num * y.den < y.num * x.den
def eq (x y : Q) : Prop := x.num * y.den = y.num * x.den

def add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def neg (x : Q) : Q := ⟨-x.num, x.den, x.den_pos⟩
def sub (x y : Q) : Q := add x (neg y)

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def inv (x : Q) (hx : 0 < x.num) : Q :=
  ⟨x.den, x.num.toNat, by omega⟩

def divNat (x : Q) (d : Nat) (hd : 0 < d) : Q :=
  ⟨x.num, x.den * d, Nat.mul_pos x.den_pos hd⟩

def pow (x : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul (pow x n) x

def sum : List Q → Q
  | [] => zero
  | x :: xs => add x (sum xs)

def prod : List Q → Q
  | [] => one
  | x :: xs => mul x (prod xs)

def nonneg (x : Q) : Prop := 0 ≤ x.num
def pos (x : Q) : Prop := 0 < x.num

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩
instance : Add Q := ⟨Q.add⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Neg Q := ⟨Q.neg⟩
instance : OfNat Q n := ⟨Q.ofNat n⟩
instance : HPow Q Nat Q := ⟨Q.pow⟩

@[simp] theorem hadd_eq (x y : Q) : x + y = Q.add x y := rfl
@[simp] theorem hsub_eq (x y : Q) : x - y = Q.sub x y := rfl
@[simp] theorem hmul_eq (x y : Q) : x * y = Q.mul x y := rfl
@[simp] theorem hneg_eq (x : Q) : -x = Q.neg x := rfl
@[simp] theorem hpow_eq (x : Q) (n : Nat) : x ^ n = Q.pow x n := rfl
@[simp] theorem hofNat_eq (n : Nat) : (OfNat.ofNat n : Q) = Q.ofNat n := rfl
@[simp] theorem hle_eq (x y : Q) : (x ≤ y) = Q.le x y := rfl
@[simp] theorem hlt_eq (x y : Q) : (x < y) = Q.lt x y := rfl

@[simp] theorem add_num (x y : Q) : (Q.add x y).num = x.num * y.den + y.num * x.den := rfl
@[simp] theorem add_den (x y : Q) : (Q.add x y).den = x.den * y.den := rfl
@[simp] theorem neg_num (x : Q) : (Q.neg x).num = -x.num := rfl
@[simp] theorem neg_den (x : Q) : (Q.neg x).den = x.den := rfl
@[simp] theorem sub_num (x y : Q) : (Q.sub x y).num = x.num * y.den + -y.num * x.den := rfl
@[simp] theorem sub_den (x y : Q) : (Q.sub x y).den = x.den * y.den := rfl
@[simp] theorem mul_num (x y : Q) : (Q.mul x y).num = x.num * y.num := rfl
@[simp] theorem mul_den (x y : Q) : (Q.mul x y).den = x.den * y.den := rfl
@[simp] theorem ofNat_num (n : Nat) : (Q.ofNat n).num = (n : Int) := rfl
@[simp] theorem ofNat_den (n : Nat) : (Q.ofNat n).den = 1 := rfl
@[simp] theorem mkQ_num (z : Int) (d : Nat) (hd : 0 < d) : (Q.mkQ z d hd).num = z := rfl
@[simp] theorem mkQ_den (z : Int) (d : Nat) (hd : 0 < d) : (Q.mkQ z d hd).den = d := rfl
@[simp] theorem divNat_num (x : Q) (d : Nat) (hd : 0 < d) : (Q.divNat x d hd).num = x.num := rfl
@[simp] theorem divNat_den (x : Q) (d : Nat) (hd : 0 < d) : (Q.divNat x d hd).den = x.den * d := rfl
@[simp] theorem inv_num (x : Q) (hx : 0 < x.num) : (Q.inv x hx).num = (x.den : Int) := rfl
@[simp] theorem inv_den (x : Q) (hx : 0 < x.num) : (Q.inv x hx).den = x.num.toNat := rfl
@[simp] theorem zero_num : Q.zero.num = 0 := rfl
@[simp] theorem zero_den : Q.zero.den = 1 := rfl
@[simp] theorem one_num : Q.one.num = 1 := rfl
@[simp] theorem one_den : Q.one.den = 1 := rfl

theorem den_pos_int (x : Q) : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos
theorem den_nonneg_int (x : Q) : (0 : Int) ≤ x.den := Int.le_of_lt x.den_pos_int

theorem eq_refl (x : Q) : eq x x := rfl
theorem eq_symm {x y : Q} (h : eq x y) : eq y x := h.symm
theorem eq_trans {x y z : Q} (h1 : eq x y) (h2 : eq y z) : eq x z := by
  unfold eq at h1 h2 ⊢
  have h : x.num * z.den * y.den = z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = (x.num * y.den) * z.den := by grind
      _ = (y.num * x.den) * z.den := by rw [h1]
      _ = (y.num * z.den) * x.den := by grind
      _ = (z.num * y.den) * x.den := by rw [h2]
      _ = z.num * x.den * y.den := by grind
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt y.den_pos_int) h

theorem le_refl (x : Q) : x ≤ x := Int.le_refl _
theorem le_of_eq {x y : Q} (h : eq x y) : x ≤ y := Int.le_of_eq h
theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := Int.le_of_lt h

theorem le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  simp only [hle_eq, le] at h1 h2 ⊢
  have h1' := Int.mul_le_mul_of_nonneg_right h1 z.den_nonneg_int
  have h2' := Int.mul_le_mul_of_nonneg_right h2 x.den_nonneg_int
  have h3 : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = x.num * y.den * z.den := by grind
      _ ≤ y.num * x.den * z.den := h1'
      _ = y.num * z.den * x.den := by grind
      _ ≤ z.num * y.den * x.den := h2'
      _ = z.num * x.den * y.den := by grind
  exact Int.le_of_mul_le_mul_right h3 y.den_pos_int

theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  simp only [hle_eq, hlt_eq, le, lt] at h1 h2 ⊢
  have h1' := Int.mul_le_mul_of_nonneg_right h1 z.den_nonneg_int
  have h2' := Int.mul_lt_mul_of_pos_right h2 x.den_pos_int
  have h3 : x.num * z.den * y.den < z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = x.num * y.den * z.den := by grind
      _ ≤ y.num * x.den * z.den := h1'
      _ = y.num * z.den * x.den := by grind
      _ < z.num * y.den * x.den := h2'
      _ = z.num * x.den * y.den := by grind
  exact Int.lt_of_mul_lt_mul_right h3 y.den_nonneg_int

theorem lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  simp only [hle_eq, hlt_eq, le, lt] at h1 h2 ⊢
  have h1' := Int.mul_lt_mul_of_pos_right h1 z.den_pos_int
  have h2' := Int.mul_le_mul_of_nonneg_right h2 x.den_nonneg_int
  have h3 : x.num * z.den * y.den < z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = x.num * y.den * z.den := by grind
      _ < y.num * x.den * z.den := h1'
      _ = y.num * z.den * x.den := by grind
      _ ≤ z.num * y.den * x.den := h2'
      _ = z.num * x.den * y.den := by grind
  exact Int.lt_of_mul_lt_mul_right h3 y.den_nonneg_int

theorem lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_le_of_lt (le_of_lt h1) h2

theorem nonneg_iff {x : Q} : x.nonneg ↔ (0 : Q) ≤ x := by
  simp [nonneg, le]

theorem pos_iff {x : Q} : x.pos ↔ (0 : Q) < x := by
  simp [pos, lt]

theorem add_nonneg {x y : Q} (hx : x.nonneg) (hy : y.nonneg) : (x + y).nonneg := by
  simp only [nonneg, hadd_eq, add_num]
  exact Int.add_nonneg (Int.mul_nonneg hx y.den_nonneg_int)
    (Int.mul_nonneg hy x.den_nonneg_int)

theorem mul_nonneg {x y : Q} (hx : x.nonneg) (hy : y.nonneg) : (x * y).nonneg :=
  Int.mul_nonneg hx hy

theorem mul_pos {x y : Q} (hx : x.pos) (hy : y.pos) : (x * y).pos :=
  Int.mul_pos hx hy

theorem inv_pos {x : Q} (hx : x.pos) : (x.inv hx).pos := x.den_pos_int

theorem pow_nonneg {x : Q} (hx : x.nonneg) (n : Nat) : (x ^ n).nonneg := by
  induction n with
  | zero => simp [nonneg, pow]
  | succ n ih => exact mul_nonneg ih hx

theorem pow_pos {x : Q} (hx : x.pos) (n : Nat) : (x ^ n).pos := by
  induction n with
  | zero => simp [pos, pow]
  | succ n ih => exact mul_pos ih hx

theorem add_le_add {x y z w : Q} (h1 : x ≤ y) (h2 : z ≤ w) : x + z ≤ y + w := by
  simp only [hle_eq, hadd_eq, le, add_num, add_den, Int.natCast_mul] at h1 h2 ⊢
  have a := Int.mul_le_mul_of_nonneg_right h1
    (Int.mul_nonneg z.den_nonneg_int w.den_nonneg_int)
  have b := Int.mul_le_mul_of_nonneg_right h2
    (Int.mul_nonneg x.den_nonneg_int y.den_nonneg_int)
  have ha : x.num * z.den * y.den * w.den ≤ y.num * x.den * z.den * w.den := by grind
  have hb : z.num * x.den * y.den * w.den ≤ w.num * x.den * y.den * z.den := by grind
  grind

theorem mul_le_mul_of_nonneg_left {x y z : Q} (h : x ≤ y) (hz : z.nonneg) :
    z * x ≤ z * y := by
  simp only [hle_eq, hmul_eq, le, mul_num, mul_den, Int.natCast_mul] at h ⊢
  have a := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hz z.den_nonneg_int)
  grind

theorem mul_le_mul_of_nonneg_right {x y z : Q} (h : x ≤ y) (hz : z.nonneg) :
    x * z ≤ y * z := by
  simp only [hle_eq, hmul_eq, le, mul_num, mul_den, Int.natCast_mul] at h ⊢
  have a := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hz z.den_nonneg_int)
  grind

theorem mul_le_mul_of_nonpos_left {x y z : Q} (h : x ≤ y) (hz : z.num ≤ 0) :
    z * y ≤ z * x := by
  simp only [hle_eq, hmul_eq, le, mul_num, mul_den, Int.natCast_mul] at h ⊢
  have hneg : 0 ≤ -z.num * z.den := Int.mul_nonneg (by omega) z.den_nonneg_int
  have a := Int.mul_le_mul_of_nonneg_left h hneg
  grind

theorem mul_le_mul {x y z w : Q} (h1 : x ≤ y) (h2 : z ≤ w)
    (hz : z.nonneg) (hy : y.nonneg) : x * z ≤ y * w :=
  le_trans (mul_le_mul_of_nonneg_right h1 hz) (mul_le_mul_of_nonneg_left h2 hy)

theorem mul_eq_congr {x₁ x₂ y₁ y₂ : Q} (hx : eq x₁ x₂) (hy : eq y₁ y₂) :
    eq (x₁ * y₁) (x₂ * y₂) := by
  simp only [eq, hmul_eq, mul_num, mul_den, Int.natCast_mul] at hx hy ⊢
  calc x₁.num * y₁.num * (x₂.den * y₂.den)
      = (x₁.num * x₂.den) * (y₁.num * y₂.den) := by grind
    _ = (x₂.num * x₁.den) * (y₂.num * y₁.den) := by rw [hx, hy]
    _ = x₂.num * y₂.num * (x₁.den * y₁.den) := by grind

theorem add_eq_congr {x₁ x₂ y₁ y₂ : Q} (hx : eq x₁ x₂) (hy : eq y₁ y₂) :
    eq (x₁ + y₁) (x₂ + y₂) := by
  simp only [eq, hadd_eq, add_num, add_den, Int.natCast_mul] at hx hy ⊢
  calc (x₁.num * y₁.den + y₁.num * x₁.den) * (x₂.den * y₂.den)
      = (x₁.num * x₂.den) * (y₁.den * y₂.den) + (y₁.num * y₂.den) * (x₁.den * x₂.den) := by grind
    _ = (x₂.num * x₁.den) * (y₁.den * y₂.den) + (y₂.num * y₁.den) * (x₁.den * x₂.den) := by rw [hx, hy]
    _ = (x₂.num * y₂.den + y₂.num * x₂.den) * (x₁.den * y₁.den) := by grind

theorem add_assoc (x y z : Q) : eq (x + y + z) (x + (y + z)) := by
  simp only [eq, hadd_eq, add_num, add_den, Int.natCast_mul]; grind

theorem add_comm (x y : Q) : eq (x + y) (y + x) := by
  simp only [eq, hadd_eq, add_num, add_den, Int.natCast_mul]; grind

theorem mul_comm (x y : Q) : eq (x * y) (y * x) := by
  simp only [eq, hmul_eq, mul_num, mul_den, Int.natCast_mul]; grind

theorem mul_assoc (x y z : Q) : eq (x * y * z) (x * (y * z)) := by
  simp only [eq, hmul_eq, mul_num, mul_den, Int.natCast_mul]; grind

theorem mul_one (x : Q) : eq (x * 1) x := by
  simp [eq]

theorem one_mul (x : Q) : eq (1 * x) x := eq_trans (mul_comm _ _) (mul_one x)

theorem mul_add (x y z : Q) : eq (x * (y + z)) (x * y + x * z) := by
  simp only [eq, hmul_eq, hadd_eq, mul_num, mul_den, add_num, add_den, Int.natCast_mul]; grind

theorem add_mul (x y z : Q) : eq ((x + y) * z) (x * z + y * z) :=
  eq_trans (mul_comm _ _) (eq_trans (mul_add _ _ _)
    (add_eq_congr (mul_comm _ _) (mul_comm _ _)))

theorem add_zero (x : Q) : eq (x + 0) x := by
  simp [eq]

theorem zero_add (x : Q) : eq (0 + x) x := by
  simp [eq]

theorem pow_num_den (x : Q) (n : Nat) :
    (x ^ n).num = x.num ^ n ∧ (x ^ n).den = x.den ^ n := by
  induction n with
  | zero => exact ⟨by simp [pow], by simp [pow]⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [hpow_eq, pow, mul_num, Int.pow_succ]; rw [← hpow_eq, ih.1]
    · simp only [hpow_eq, pow, mul_den, Nat.pow_succ]; rw [← hpow_eq, ih.2]

theorem pow_add (x : Q) (m n : Nat) : eq (x ^ (m + n)) (x ^ m * x ^ n) := by
  induction n with
  | zero => exact eq_symm (mul_one _)
  | succ n ih =>
    change eq (x ^ (m + n) * x) (x ^ m * (x ^ n * x))
    exact eq_trans (mul_eq_congr ih (eq_refl x)) (mul_assoc _ _ _)

theorem sum_nonneg {xs : List Q} (h : ∀ x ∈ xs, x.nonneg) : (sum xs).nonneg := by
  induction xs with
  | nil => simp [sum, nonneg]
  | cons x xs ih =>
    exact add_nonneg (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_mono {α : Type} {xs : List α} {f g : α → Q}
    (h : ∀ x ∈ xs, f x ≤ g x) : sum (xs.map f) ≤ sum (xs.map g) := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_lmul {α : Type} (c : Q) (xs : List α) (f : α → Q) :
    eq (c * sum (xs.map f)) (sum (xs.map (fun x => c * f x))) := by
  induction xs with
  | nil => simp [sum, eq]
  | cons x xs ih =>
    exact eq_trans (mul_add _ _ _) (add_eq_congr (eq_refl _) ih)

theorem sum_rmul {α : Type} (xs : List α) (f : α → Q) (c : Q) :
    eq (sum (xs.map f) * c) (sum (xs.map (fun x => f x * c))) := by
  induction xs with
  | nil => simp [sum, eq]
  | cons x xs ih =>
    exact eq_trans (add_mul _ _ _) (add_eq_congr (eq_refl _) ih)

theorem sum_add {α : Type} (xs : List α) (f g : α → Q) :
    eq (sum (xs.map (fun x => f x + g x))) (sum (xs.map f) + sum (xs.map g)) := by
  induction xs with
  | nil => exact eq_symm (add_zero 0)
  | cons x xs ih =>
    change eq (f x + g x + sum (xs.map (fun x => f x + g x)))
      ((f x + sum (xs.map f)) + (g x + sum (xs.map g)))
    refine eq_trans (add_eq_congr (eq_refl _) ih) ?_
    have h1 : eq (f x + g x + (sum (xs.map f) + sum (xs.map g)))
        (f x + (g x + (sum (xs.map f) + sum (xs.map g)))) := add_assoc _ _ _
    have h2 : eq (g x + (sum (xs.map f) + sum (xs.map g)))
        (sum (xs.map f) + (g x + sum (xs.map g))) :=
      eq_trans (eq_symm (add_assoc _ _ _))
        (eq_trans (add_eq_congr (add_comm _ _) (eq_refl _)) (add_assoc _ _ _))
    exact eq_trans h1 (eq_trans (add_eq_congr (eq_refl _) h2) (eq_symm (add_assoc _ _ _)))

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Q) :
    eq (sum (xs.map fun x => sum (ys.map fun y => f x y)))
       (sum (ys.map fun y => sum (xs.map fun x => f x y))) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact eq_refl _
    | cons y ys ih => exact eq_symm (eq_trans (zero_add _) (eq_symm ih))
  | cons x xs ih =>
    simp only [List.map_cons, sum]
    exact eq_trans (add_eq_congr (eq_refl _) ih) (eq_symm (sum_add ys _ _))

theorem sum_const {α : Type} (xs : List α) (c : Q) :
    eq (sum (xs.map fun _ => c)) (ofNat xs.length * c) := by
  induction xs with
  | nil => simp [sum, eq]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, sum]
    refine eq_trans (add_eq_congr (eq_refl c) ih) ?_
    simp only [eq, hadd_eq, hmul_eq, add_num, add_den, mul_num, mul_den, ofNat_num, ofNat_den,
      Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    grind

theorem sum_congr {α : Type} {xs : List α} {f g : α → Q}
    (h : ∀ x ∈ xs, eq (f x) (g x)) : eq (sum (xs.map f)) (sum (xs.map g)) := by
  induction xs with
  | nil => exact eq_refl _
  | cons x xs ih =>
    exact add_eq_congr (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prod_pos {xs : List Q} (h : ∀ x ∈ xs, x.pos) : (prod xs).pos := by
  induction xs with
  | nil => simp [prod, pos]
  | cons x xs ih =>
    exact mul_pos (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prod_nonneg {xs : List Q} (h : ∀ x ∈ xs, x.nonneg) : (prod xs).nonneg := by
  induction xs with
  | nil => simp [prod, nonneg]
  | cons x xs ih =>
    exact mul_nonneg (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prod_le_pow {α : Type} (xs : List α) (f : α → Q) (c : Q)
    (h0 : ∀ x ∈ xs, (f x).nonneg) (hle : ∀ x ∈ xs, f x ≤ c) :
    prod (xs.map f) ≤ c ^ xs.length := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, prod, hpow_eq, pow]
    have hx0 := h0 x (List.mem_cons_self ..)
    have hxc := hle x (List.mem_cons_self ..)
    have hc0 : c.nonneg := nonneg_iff.mpr (le_trans (nonneg_iff.mp hx0) hxc)
    have hrest := ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
      (fun y hy => hle y (List.mem_cons_of_mem _ hy))
    have h1 := mul_le_mul hxc hrest (prod_nonneg fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact h0 y (List.mem_cons_of_mem _ hy)) hc0
    exact le_trans h1 (le_of_eq (mul_comm c (c ^ xs.length)))

end Q

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

/-! ## Exact integer chord inequality (zero `Real`) -/

/-- Discrete convexity of `k ↦ p^k * q^(A-k)` for `0 ≤ p, q` and `y ≤ A`. -/
theorem chord_int {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) {y A : Nat} (hy : y ≤ A) :
    (A : Int) * (p ^ y * q ^ (A - y)) ≤ ((A - y : Nat) : Int) * q ^ A + (y : Int) * p ^ A := by
  cases A with
  | zero =>
    have : y = 0 := by omega
    subst y; simp
  | succ A =>
    by_cases hlast : y = A + 1
    · subst y; simp
    by_cases hfirst : y = 0
    · subst y; simp
    have hyA : y ≤ A := by omega
    have hmono : ∀ a b, a ≤ b → b ≤ A →
        p ^ a * q ^ (A - a) * (p - q) ≤ p ^ b * q ^ (A - b) * (p - q) := by
      intro a b hab hbA
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction k with
      | zero => simp
      | succ k ihk =>
        have hstep : 0 ≤ p ^ (a + k) * q ^ (A - (a + k + 1)) * ((p - q) * (p - q)) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg hp) (Int.pow_nonneg hq)) (sq_nn (p - q))
        have heq : p ^ (a + k + 1) * q ^ (A - (a + k + 1)) * (p - q) -
            p ^ (a + k) * q ^ (A - (a + k)) * (p - q) =
            p ^ (a + k) * q ^ (A - (a + k + 1)) * ((p - q) * (p - q)) := by
          have hsub : A - (a + k) = A - (a + k + 1) + 1 := by omega
          rw [hsub, Int.pow_succ, Int.pow_succ]
          grind
        have hle : p ^ (a + k) * q ^ (A - (a + k)) * (p - q) ≤
            p ^ (a + k + 1) * q ^ (A - (a + k + 1)) * (p - q) := by omega
        exact Int.le_trans (ihk (by omega) (by omega)) hle
    have hdiff_lo : p ^ y * q ^ (A + 1 - y) - q ^ (A + 1) ≤
        (y : Int) * (p ^ y * q ^ (A - y) * (p - q)) := by
      have htel : ∀ k, k ≤ y →
          p ^ k * q ^ (A + 1 - k) - q ^ (A + 1) ≤
            (k : Int) * (p ^ y * q ^ (A - y) * (p - q)) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hs := hmono k y (by omega) hyA
          have hsub : A + 1 - k = A - k + 1 := by omega
          have hsub2 : A + 1 - (k + 1) = A - k := by omega
          have he : p ^ (k + 1) * q ^ (A + 1 - (k + 1)) - p ^ k * q ^ (A + 1 - k) =
              p ^ k * q ^ (A - k) * (p - q) := by
            rw [hsub, hsub2, Int.pow_succ, Int.pow_succ]; grind
          have := ihk (by omega)
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
          omega
      exact htel y (Nat.le_refl y)
    have hdiff_hi : ((A + 1 - y : Nat) : Int) * (p ^ y * q ^ (A - y) * (p - q)) ≤
        p ^ (A + 1) - p ^ y * q ^ (A + 1 - y) := by
      have htel : ∀ k, y + k ≤ A + 1 →
          (k : Int) * (p ^ y * q ^ (A - y) * (p - q)) ≤
            p ^ (y + k) * q ^ (A + 1 - (y + k)) - p ^ y * q ^ (A + 1 - y) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hs := hmono y (y + k) (by omega) (by omega)
          have hsub : A + 1 - (y + k) = A - (y + k) + 1 := by omega
          have hsub2 : A + 1 - (y + (k + 1)) = A - (y + k) := by omega
          have he : p ^ (y + (k + 1)) * q ^ (A + 1 - (y + (k + 1))) -
              p ^ (y + k) * q ^ (A + 1 - (y + k)) =
              p ^ (y + k) * q ^ (A - (y + k)) * (p - q) := by
            rw [hsub, hsub2, show y + (k + 1) = y + k + 1 by omega, Int.pow_succ, Int.pow_succ]
            grind
          have := ihk (by omega)
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
          omega
      have ht := htel (A + 1 - y) (by omega)
      have heq : y + (A + 1 - y) = A + 1 := by omega
      rw [heq, Nat.sub_self, Int.pow_zero, Int.mul_one] at ht
      exact ht
    have hm1 := Int.mul_le_mul_of_nonneg_left hdiff_lo (Int.natCast_nonneg (A + 1 - y))
    have hm2 := Int.mul_le_mul_of_nonneg_left hdiff_hi (Int.natCast_nonneg y)
    have hcomm : ((A + 1 - y : Nat) : Int) * ((y : Int) * (p ^ y * q ^ (A - y) * (p - q))) =
        (y : Int) * (((A + 1 - y : Nat) : Int) * (p ^ y * q ^ (A - y) * (p - q))) := by grind
    rw [hcomm] at hm1
    have hcomb := Int.le_trans hm1 hm2
    have hcast : ((A + 1 - y : Nat) : Int) + (y : Int) = ((A + 1 : Nat) : Int) := by omega
    rw [Int.mul_sub, Int.mul_sub] at hcomb
    have hlin : (((A + 1 - y : Nat) : Int) + (y : Int)) * (p ^ y * q ^ (A + 1 - y)) ≤
        ((A + 1 - y : Nat) : Int) * q ^ (A + 1) + (y : Int) * p ^ (A + 1) := by
      rw [Int.add_mul]; omega
    rwa [hcast] at hlin

/-- Rational chord inequality: for `0 ≤ r` and `y ≤ A` (`0 < A`),
    `r^y ≤ 1 + (r^A - 1) * (y / A)`. -/
theorem chord_q {r : Q} (hr : r.nonneg) {y A : Nat} (hA : 0 < A) (hy : y ≤ A) :
    r ^ y ≤ 1 + (r ^ A - 1) * Q.mkQ y A hA := by
  have hc := chord_int hr r.den_nonneg_int hy
  obtain ⟨hn, hd⟩ := Q.pow_num_den r y
  obtain ⟨hnA, hdA⟩ := Q.pow_num_den r A
  have hpos_d : (0 : Int) < (r.den : Int) ^ y := Int.pow_pos r.den_pos_int
  simp only [Q.hle_eq, Q.le, Q.hadd_eq, Q.hsub_eq, Q.hmul_eq, Q.hofNat_eq,
    Q.add_num, Q.add_den, Q.sub_num, Q.sub_den, Q.mul_num, Q.mul_den,
    Q.ofNat_num, Q.ofNat_den, Q.mkQ_num, Q.mkQ_den, hn, hd, hnA, hdA,
    Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.mul_one, Int.one_mul]
  have hsplit : (r.den : Int) ^ A = (r.den : Int) ^ (A - y) * (r.den : Int) ^ y := by
    rw [← Int.pow_add, Nat.sub_add_cancel hy]
  have hc' : (A : Int) * (r.num ^ y * (r.den : Int) ^ (A - y)) * (r.den : Int) ^ y ≤
      (((A - y : Nat) : Int) * (r.den : Int) ^ A + (y : Int) * r.num ^ A) * (r.den : Int) ^ y :=
    Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hpos_d)
  have hAcast : ((A - y : Nat) : Int) = (A : Int) - (y : Int) := by omega
  rw [hAcast] at hc'
  calc r.num ^ y * ((r.den : Int) ^ A * (A : Int))
      = (A : Int) * (r.num ^ y * (r.den : Int) ^ A) := by ac_rfl
    _ = (A : Int) * (r.num ^ y * (r.den : Int) ^ (A - y)) * (r.den : Int) ^ y := by
          rw [hsplit]; ac_rfl
    _ ≤ (((A : Int) - (y : Int)) * (r.den : Int) ^ A + (y : Int) * r.num ^ A) * (r.den : Int) ^ y := hc'
    _ = ((r.den : Int) ^ A * (A : Int) + (r.num ^ A + -1 * (r.den : Int) ^ A) * (y : Int)) * (r.den : Int) ^ y := by
          congr 1; grind

/-! ## Elementary rational power bounds (Bernoulli, quadratic) -/

theorem bernoulli_add {u : Q} (hu : u.nonneg) (k : Nat) :
    1 + Q.ofNat k * u ≤ (1 + u) ^ k := by
  induction k with
  | zero => simp [Q.le, Q.pow]
  | succ k ih =>
    have h1u : (1 + u).nonneg := Q.add_nonneg (by simp [Q.nonneg]) hu
    have hstep := Q.mul_le_mul_of_nonneg_right ih h1u
    refine Q.le_trans ?_ hstep
    simp only [Q.hle_eq, Q.le, Q.hadd_eq, Q.hmul_eq, Q.hofNat_eq,
      Q.add_num, Q.add_den, Q.mul_num, Q.mul_den, Q.ofNat_num, Q.ofNat_den,
      Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.mul_one, Int.one_mul]
    have hsq : 0 ≤ (k : Int) * (u.num * u.num) := Int.mul_nonneg (Int.natCast_nonneg k) (sq_nn u.num)
    have hgoal : ((u.den : Int) + ((k : Int) + 1) * u.num) * ((u.den : Int) * (u.den : Int)) ≤
        ((u.den : Int) + (k : Int) * u.num) * ((u.den : Int) + u.num) * (u.den : Int) := by
      have hdiff : ((u.den : Int) + (k : Int) * u.num) * ((u.den : Int) + u.num) * (u.den : Int) -
          ((u.den : Int) + ((k : Int) + 1) * u.num) * ((u.den : Int) * (u.den : Int)) =
          ((k : Int) * (u.num * u.num)) * (u.den : Int) := by grind
      have := Int.mul_nonneg hsq u.den_nonneg_int
      omega
    exact hgoal

theorem bernoulli_sub {u : Q} (_hu0 : u.nonneg) (hu1 : u ≤ 1) (k : Nat) :
    1 - Q.ofNat k * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp [Q.le, Q.pow]
  | succ k ih =>
    have h1u : (1 - u).nonneg := by
      simp only [Q.nonneg, Q.hsub_eq, Q.sub_num, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den]
      simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hu1
      omega
    have hstep := Q.mul_le_mul_of_nonneg_right ih h1u
    refine Q.le_trans ?_ hstep
    simp only [Q.hle_eq, Q.le, Q.hsub_eq, Q.hmul_eq, Q.hofNat_eq,
      Q.sub_num, Q.sub_den, Q.mul_num, Q.mul_den, Q.ofNat_num, Q.ofNat_den,
      Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.mul_one, Int.one_mul]
    have hsq : 0 ≤ (k : Int) * (u.num * u.num) := Int.mul_nonneg (Int.natCast_nonneg k) (sq_nn u.num)
    have hdiff : ((u.den : Int) + -(k : Int) * u.num) * ((u.den : Int) + -u.num) * (u.den : Int) -
        ((u.den : Int) + -((k : Int) + 1) * u.num) * ((u.den : Int) * (u.den : Int)) =
        ((k : Int) * (u.num * u.num)) * (u.den : Int) := by grind
    have hnn := Int.mul_nonneg hsq u.den_nonneg_int
    grind

/-- Exact quadratic upper bound: `(1 - t/N)^N ≤ 1 - t + t^2/2` for all `0 ≤ t ≤ 1, N ≥ 1`. -/
theorem one_sub_div_pow_le {t : Q} (ht0 : t.nonneg) (ht1 : t ≤ 1) {N : Nat} (hN : 0 < N) :
    (1 - t.divNat N hN) ^ N ≤ 1 - t + t * t * Q.mkQ 1 2 (by omega) := by
  have haux : ∀ k, k ≤ N →
      (1 - t.divNat N hN) ^ k ≤
        1 - Q.mkQ k N hN * t + (Q.mkQ k N hN * t) * (Q.mkQ k N hN * t) * Q.mkQ 1 2 (by omega) := by
    intro k hk
    induction k with
    | zero => simp [Q.le, Q.pow]
    | succ k ih =>
      have hu : (1 - t.divNat N hN).nonneg := by
        simp only [Q.nonneg, Q.hsub_eq, Q.sub_num, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den,
          Q.divNat_num, Q.divNat_den, Int.natCast_mul]
        simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at ht1
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ N by omega) t.den_nonneg_int
        omega
      have hstep := Q.mul_le_mul_of_nonneg_right (ih (by omega)) hu
      refine Q.le_trans hstep ?_
      let D : Int := (N : Int) * t.den
      let X : Int := t.num
      have hD_nn : 0 ≤ D := Int.mul_nonneg (Int.natCast_nonneg N) t.den_nonneg_int
      have hcore : 0 ≤ D * (X * X) + (k : Int) * (k : Int) * (X * X * X) :=
        Int.add_nonneg (Int.mul_nonneg hD_nn (sq_nn X))
          (Int.mul_nonneg (sq_nn (k : Int)) (Int.mul_nonneg (sq_nn X) ht0))
      have hpoly :
          (2 * D * D - 2 * (k : Int) * X * D + (k : Int) * (k : Int) * X * X) * (D - X) ≤
          (2 * D * D - 2 * ((k : Int) + 1) * X * D + ((k : Int) + 1) * ((k : Int) + 1) * X * X) * D := by
        have hdiff :
            (2 * D * D - 2 * ((k : Int) + 1) * X * D + ((k : Int) + 1) * ((k : Int) + 1) * X * X) * D -
            (2 * D * D - 2 * (k : Int) * X * D + (k : Int) * (k : Int) * X * X) * (D - X) =
            D * (X * X) + (k : Int) * (k : Int) * (X * X * X) := by grind
        omega
      have hscale :
          ((2 * D * D - 2 * (k : Int) * X * D + (k : Int) * (k : Int) * X * X) * (D - X)) *
            (2 * D * D * D * D) ≤
          ((2 * D * D - 2 * ((k : Int) + 1) * X * D + ((k : Int) + 1) * ((k : Int) + 1) * X * X) * D) *
            (2 * D * D * D * D) :=
        Int.mul_le_mul_of_nonneg_right hpoly
          (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hD_nn) hD_nn) hD_nn) hD_nn)
      simp only [Q.hle_eq, Q.le, Q.hadd_eq, Q.hsub_eq, Q.hmul_eq, Q.hofNat_eq,
        Q.add_num, Q.add_den, Q.sub_num, Q.sub_den, Q.mul_num, Q.mul_den,
        Q.divNat_num, Q.divNat_den, Q.ofNat_num, Q.ofNat_den, Q.mkQ_num, Q.mkQ_den,
        Int.natCast_mul, Int.natCast_add, Int.natCast_one, Int.mul_one, Int.one_mul]
      have hL : ((D + -((k : Int) * X)) * (D * D * (2 : Nat)) + (k : Int) * X * ((k : Int) * X) * D) * (D + -X) *
          (D * (D * D * (2 : Nat))) =
          ((2 * D * D - 2 * (k : Int) * X * D + (k : Int) * (k : Int) * X * X) * (D - X)) *
            (2 * D * D * D * D) := by norm_cast; grind
      have hR : ((D + -(((k : Int) + 1) * X)) * (D * D * (2 : Nat)) + ((k : Int) + 1) * X * (((k : Int) + 1) * X) * D) *
          (D * (D * D * (2 : Nat)) * D) =
          ((2 * D * D - 2 * ((k : Int) + 1) * X * D + ((k : Int) + 1) * ((k : Int) + 1) * X * X) * D) *
            (2 * D * D * D * D) := by norm_cast; grind
      have hD_eq : (t.den : Int) * (N : Int) = D := by grind
      simp only [hD_eq]
      rw [show (N : Int) * t.den = D from rfl]
      rw [show t.num = X from rfl]
      rw [hL, hR]; exact hscale
  have hfinal := haux N (Nat.le_refl N)
  refine Q.le_trans hfinal (Q.le_of_eq ?_)
  have hNN : Q.eq (Q.mkQ N N hN) 1 := by simp [Q.eq]
  have hmul : Q.eq (Q.mkQ N N hN * t) t :=
    Q.eq_trans (Q.mul_eq_congr hNN (Q.eq_refl t)) (Q.one_mul t)
  exact Q.add_eq_congr
    (Q.add_eq_congr (Q.eq_refl 1) (by
      simp only [Q.eq, Q.hmul_eq, Q.neg_num, Q.neg_den, Q.mul_num, Q.mul_den,
        Q.mkQ_num, Q.mkQ_den, Int.natCast_mul]; grind))
    (Q.mul_eq_congr (Q.mul_eq_congr hmul hmul) (Q.eq_refl _))

/-! ## Simultaneous potential schedule (binary-08.typ / binary-09.typ §3.2) -/

/-- Specification of one upper or lower test across `b.length` rounds.
All bounds `b_j` are predetermined before round 1. -/
structure TestSpec where
  isUpper : Bool
  A : Nat
  A_pos : 0 < A
  eps : Q
  eps_pos : eps.pos
  eps_le_one : eps ≤ 1
  b : List Q
  b_nonneg : ∀ x ∈ b, x.nonneg
  /-- For lower tests, `b_j ≤ A` so every factor `1 + (r^A - 1) b_j / A > 0`. -/
  b_le_A : isUpper = false → ∀ x ∈ b, x ≤ Q.ofNat A
  theta : Nat
  /-- Upper: `(1+ε) B_0 ≤ θ < (1+ε) B_0 + 1`. Lower: `(1-ε) B_0 - 1 < θ ≤ (1-ε) B_0`. -/
  theta_spec :
    if isUpper then (1 + eps) * Q.sum b ≤ Q.ofNat theta ∧ Q.ofNat theta < (1 + eps) * Q.sum b + 1
    else Q.ofNat theta ≤ (1 - eps) * Q.sum b ∧ (1 - eps) * Q.sum b < Q.ofNat (theta + 1)

/-- Base `r_+ = 1 + ε/(4A)` (upper) or `r_- = 1 - ε/(4A)` (lower). -/
def TestSpec.r (t : TestSpec) : Q :=
  let step := t.eps.divNat (4 * t.A) (by have := t.A_pos; omega)
  if t.isUpper then 1 + step else 1 - step

theorem TestSpec.r_pos (t : TestSpec) : t.r.pos := by
  unfold TestSpec.r
  have hA : (1 : Int) ≤ t.A := by have := t.A_pos; omega
  have hd : (0 : Int) < t.eps.den := t.eps.den_pos_int
  cases t.isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte, Q.pos, Q.hsub_eq, Q.sub_num, Q.hofNat_eq,
      Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den, Int.natCast_mul]
    have h1 := t.eps_le_one
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at h1
    have hle : (t.eps.den : Int) ≤ (t.eps.den : Int) * t.A := by
      have := Int.mul_le_mul_of_nonneg_left hA (Int.le_of_lt hd)
      omega
    have hpos : (0 : Int) < (t.eps.den : Int) * t.A := Int.lt_of_lt_of_le hd hle
    have h4 : (t.eps.den : Int) * ((4 : Nat) * (t.A : Int)) = 4 * ((t.eps.den : Int) * t.A) := by grind
    rw [h4]; omega
  · simp only [↓reduceIte, Q.pos, Q.hadd_eq, Q.add_num, Q.hofNat_eq,
      Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den, Int.natCast_mul]
    have hp : 0 < t.eps.num := t.eps_pos
    have : (0 : Int) < (t.eps.den : Int) * ((4 : Nat) * (t.A : Int)) := Int.mul_pos hd (by omega)
    omega

theorem TestSpec.r_nonneg (t : TestSpec) : t.r.nonneg := Int.le_of_lt t.r_pos

theorem TestSpec.r_ge_one {t : TestSpec} (hu : t.isUpper = true) : (1 : Q) ≤ t.r := by
  unfold TestSpec.r
  simp only [hu, ↓reduceIte, Q.hle_eq, Q.le, Q.hadd_eq, Q.add_num, Q.add_den,
    Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den]
  have hp : 0 < t.eps.num := t.eps_pos; omega

theorem TestSpec.r_le_one {t : TestSpec} (hu : t.isUpper = false) : t.r ≤ 1 := by
  unfold TestSpec.r
  simp only [hu, Bool.false_eq_true, ↓reduceIte, Q.hle_eq, Q.le, Q.hsub_eq, Q.sub_num, Q.sub_den,
    Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den]
  have hp : 0 < t.eps.num := t.eps_pos; omega

/-- Per-round factor `1 + (r^A - 1) * b_j / A`. -/
def TestSpec.factor (t : TestSpec) (bj : Q) : Q :=
  1 + (t.r ^ t.A - 1) * bj.divNat t.A t.A_pos

theorem TestSpec.factor_pos (t : TestSpec) {bj : Q} (hb0 : bj.nonneg)
    (hbA : t.isUpper = false → bj ≤ Q.ofNat t.A) : (t.factor bj).pos := by
  unfold TestSpec.factor
  obtain ⟨hn, hd⟩ := Q.pow_num_den t.r t.A
  have hApos : (0 : Int) < t.A := Int.natCast_pos.mpr t.A_pos
  have hdpos : (0 : Int) < (t.r.den : Int) ^ t.A := Int.pow_pos t.r.den_pos_int
  simp only [Q.pos, Q.hadd_eq, Q.hsub_eq, Q.hmul_eq, Q.hofNat_eq,
    Q.add_num, Q.sub_num, Q.mul_num, Q.mul_den, Q.sub_den, Q.ofNat_num, Q.ofNat_den,
    Q.divNat_num, Q.divNat_den, hn, hd, Int.natCast_mul, Int.natCast_pow, Int.natCast_one,
    Int.mul_one, Int.one_mul]
  cases hu : t.isUpper
  · have hle := hbA hu
    simp only [Q.hle_eq, Q.le, Q.ofNat_num, Q.ofNat_den] at hle
    have hrpos : 0 < t.r.num ^ t.A := Int.pow_pos t.r_pos
    have hle' : bj.num ≤ (bj.den : Int) * t.A := by rw [Int.mul_comm]; omega
    have hsum : 0 < (t.r.den : Int) ^ t.A * ((bj.den : Int) * t.A - bj.num) +
        t.r.num ^ t.A * bj.num := by
      by_cases h0 : bj.num = 0
      · rw [h0, Int.sub_zero, Int.mul_zero, Int.add_zero]
        exact Int.mul_pos hdpos (Int.mul_pos bj.den_pos_int hApos)
      · exact Int.add_pos_of_nonneg_of_pos
          (Int.mul_nonneg (Int.le_of_lt hdpos) (by omega))
          (Int.mul_pos hrpos (by change 0 ≤ bj.num at hb0; omega))
    have heq : (t.r.den : Int) ^ t.A * ((bj.den : Int) * t.A) +
        (t.r.num ^ t.A + -1 * (t.r.den : Int) ^ t.A) * bj.num =
        (t.r.den : Int) ^ t.A * ((bj.den : Int) * t.A - bj.num) +
        t.r.num ^ t.A * bj.num := by grind
    rw [heq]; exact hsum
  · have hr1 := t.r_ge_one hu
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hr1
    have hr1' : (t.r.den : Int) ≤ t.r.num := by omega
    have hpow_le : (t.r.den : Int) ^ t.A ≤ t.r.num ^ t.A := by
      have : ∀ k : Nat, (t.r.den : Int) ^ k ≤ t.r.num ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Int.pow_succ, Int.pow_succ]
          exact Int.mul_le_mul ih hr1' t.r.den_nonneg_int (Int.pow_nonneg t.r_nonneg)
      exact this t.A
    exact Int.add_pos_of_pos_of_nonneg
      (Int.mul_pos hdpos (Int.mul_pos bj.den_pos_int hApos))
      (Int.mul_nonneg (by omega) hb0)

/-- Potential after `i` rounds with cumulative count `S`:
    `r^(S - θ) * ∏_{j ≥ i} factor(b_j)`. -/
def TestSpec.pot (t : TestSpec) (i S : Nat) : Q :=
  t.r ^ S * (t.r.inv t.r_pos) ^ t.theta * Q.prod ((t.b.drop i).map t.factor)

theorem TestSpec.pot_pos (t : TestSpec) (i S : Nat) : (t.pot i S).pos := by
  unfold TestSpec.pot
  have hprod : (Q.prod ((t.b.drop i).map t.factor)).pos := by
    apply Q.prod_pos
    intro x hx
    obtain ⟨bj, hbj, rfl⟩ := List.mem_map.mp hx
    have hmem : bj ∈ t.b := List.mem_of_mem_drop hbj
    exact t.factor_pos (t.b_nonneg bj hmem) (fun h => t.b_le_A h bj hmem)
  exact Q.mul_pos (Q.mul_pos (Q.pow_pos t.r_pos _) (Q.pow_pos (Q.inv_pos t.r_pos) _)) hprod

theorem TestSpec.pot_nonneg (t : TestSpec) (i S : Nat) : (t.pot i S).nonneg :=
  Int.le_of_lt (t.pot_pos i S)

/-- At completion (`i = t.b.length`), `pot < 1` forces strict threshold success. -/
theorem TestSpec.pass_of_pot_lt_one (t : TestSpec) {S : Nat}
    (h : t.pot t.b.length S < 1) :
    if t.isUpper then S < t.theta else t.theta < S := by
  unfold TestSpec.pot at h
  rw [List.drop_length, List.map_nil] at h
  obtain ⟨h1n, h1d⟩ := Q.pow_num_den t.r S
  obtain ⟨h2n, h2d⟩ := Q.pow_num_den (t.r.inv t.r_pos) t.theta
  have hle_pow : ∀ (a b : Int), 0 ≤ a → a ≤ b → ∀ k : Nat, a ^ k ≤ b ^ k := by
    intro a b ha hab k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.pow_succ, Int.pow_succ]
      exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (Int.le_trans ha hab))
  cases hu : t.isUpper
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply Classical.byContradiction
    intro hle
    have hS : S ≤ t.theta := Nat.le_of_not_lt hle
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hS
    have hnum_le : t.r.num ≤ t.r.den := by
      have := t.r_le_one hu
      simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at this; omega
    have hge1 : (1 : Q) ≤ t.r ^ S * (t.r.inv t.r_pos) ^ t.theta * Q.prod [] := by
      simp only [Q.hle_eq, Q.le, Q.hmul_eq, Q.mul_num, Q.mul_den, Q.prod,
        Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.one_num, Q.one_den,
        h1n, h1d, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.one_mul, Int.mul_one]
      rw [h2n, h2d]; simp only [Q.inv, Int.natCast_pow]
      rw [Int.toNat_of_nonneg t.r_nonneg, hk, Int.pow_add, Int.pow_add]
      have hp := hle_pow t.r.num t.r.den t.r_nonneg hnum_le k
      have hpos : 0 ≤ (t.r.den : Int) ^ S * t.r.num ^ S :=
        Int.mul_nonneg (Int.pow_nonneg t.r.den_nonneg_int) (Int.pow_nonneg t.r_nonneg)
      calc (t.r.den : Int) ^ S * (t.r.num ^ S * t.r.num ^ k)
          = (t.r.den : Int) ^ S * t.r.num ^ S * t.r.num ^ k := by ac_rfl
        _ ≤ (t.r.den : Int) ^ S * t.r.num ^ S * (t.r.den : Int) ^ k :=
            Int.mul_le_mul_of_nonneg_left hp hpos
        _ = t.r.num ^ S * ((t.r.den : Int) ^ S * (t.r.den : Int) ^ k) := by ac_rfl
    have hlt := Q.lt_of_le_of_lt hge1 h
    simp [Q.lt] at hlt
  · simp only [↓reduceIte]
    apply Classical.byContradiction
    intro hle
    have hS : t.theta ≤ S := Nat.le_of_not_lt hle
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hS
    have hden_le : (t.r.den : Int) ≤ t.r.num := by
      have := t.r_ge_one hu
      simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at this; omega
    have hge1 : (1 : Q) ≤ t.r ^ S * (t.r.inv t.r_pos) ^ t.theta * Q.prod [] := by
      simp only [Q.hle_eq, Q.le, Q.hmul_eq, Q.mul_num, Q.mul_den, Q.prod,
        Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.one_num, Q.one_den,
        h1n, h1d, Int.natCast_mul, Int.natCast_pow, Int.natCast_one, Int.one_mul, Int.mul_one]
      rw [h2n, h2d]; simp only [Q.inv, Int.natCast_pow]
      rw [Int.toNat_of_nonneg t.r_nonneg, hk, Int.pow_add, Int.pow_add]
      have hp := hle_pow t.r.den t.r.num t.r.den_nonneg_int hden_le k
      have hpos : 0 ≤ (t.r.den : Int) ^ t.theta * t.r.num ^ t.theta :=
        Int.mul_nonneg (Int.pow_nonneg t.r.den_nonneg_int) (Int.pow_nonneg t.r_nonneg)
      calc (t.r.den : Int) ^ t.theta * (t.r.den : Int) ^ k * t.r.num ^ t.theta
          = (t.r.den : Int) ^ t.theta * t.r.num ^ t.theta * (t.r.den : Int) ^ k := by ac_rfl
        _ ≤ (t.r.den : Int) ^ t.theta * t.r.num ^ t.theta * t.r.num ^ k :=
            Int.mul_le_mul_of_nonneg_left hp hpos
        _ = t.r.num ^ t.theta * t.r.num ^ k * (t.r.den : Int) ^ t.theta := by ac_rfl
    have hlt := Q.lt_of_le_of_lt hge1 h
    simp [Q.lt] at hlt

/-- Exact rounding lemma for upper test (`theta = ⌈x⌉`):
    `x ≤ theta < x + 1` and `S < theta` ⇒ `S ≤ x`. -/
theorem int_le_of_lt_ceil {x : Q} {theta S : Nat}
    (hceil : Q.ofNat theta < x + 1) (hS : S < theta) : Q.ofNat S ≤ x := by
  have h1 : Q.ofNat S + 1 ≤ Q.ofNat theta := by simp [Q.le]; omega
  have h2 : Q.ofNat S + 1 < x + 1 := Q.lt_of_le_of_lt h1 hceil
  simp only [Q.hlt_eq, Q.lt, Q.hadd_eq, Q.add_num, Q.add_den,
    Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Int.natCast_mul, Int.natCast_one, Int.mul_one] at h2
  rw [Int.add_mul, Int.one_mul] at h2
  simp only [Q.hle_eq, Q.le, Q.ofNat_num, Q.ofNat_den]
  omega

/-- Exact rounding lemma for lower test (`theta = ⌊x⌋`):
    `x - 1 < theta ≤ x` and `theta < S` ⇒ `x ≤ S`. -/
theorem int_ge_of_floor_lt {x : Q} {theta S : Nat}
    (hfloor : x < Q.ofNat (theta + 1)) (hS : theta < S) : x ≤ Q.ofNat S := by
  have h1 : Q.ofNat (theta + 1) ≤ Q.ofNat S := by simp [Q.le]; omega
  exact Q.le_of_lt (Q.lt_of_lt_of_le hfloor h1)

/-- Strict integer pass implies the unrounded relative-error bound (`short-audit.md` §1 item 2). -/
theorem TestSpec.real_bound_of_pass (t : TestSpec) {S : Nat}
    (h : if t.isUpper then S < t.theta else t.theta < S) :
    if t.isUpper then Q.ofNat S ≤ (1 + t.eps) * Q.sum t.b
    else (1 - t.eps) * Q.sum t.b ≤ Q.ofNat S := by
  have hts := t.theta_spec
  cases hu : t.isUpper
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at h hts ⊢
    exact int_ge_of_floor_lt hts.2 h
  · simp only [hu, ↓reduceIte] at h hts ⊢
    exact int_le_of_lt_ceil hts.2 h

/-! ## Common finite probability law and deterministic selection -/

/-- Finite discrete distribution with nonnegative weights summing to `1`. -/
structure Dist (α : Type) where
  support : List (α × Q)
  w_nonneg : ∀ p ∈ support, p.2.nonneg
  sum_one : Q.eq (Q.sum (support.map Prod.snd)) 1

def Dist.expect {α : Type} (μ : Dist α) (f : α → Q) : Q :=
  Q.sum (μ.support.map fun p => p.2 * f p.1)

theorem Dist.expect_mono {α : Type} (μ : Dist α) {f g : α → Q}
    (h : ∀ p ∈ μ.support, f p.1 ≤ g p.1) : μ.expect f ≤ μ.expect g :=
  Q.sum_mono fun p hp => Q.mul_le_mul_of_nonneg_left (h p hp) (μ.w_nonneg p hp)

theorem Dist.expect_eq_congr {α : Type} (μ : Dist α) {f g : α → Q}
    (h : ∀ p ∈ μ.support, Q.eq (f p.1) (g p.1)) : Q.eq (μ.expect f) (μ.expect g) :=
  Q.sum_congr fun p hp => Q.mul_eq_congr (Q.eq_refl _) (h p hp)

theorem Dist.expect_const {α : Type} (μ : Dist α) (c : Q) :
    Q.eq (μ.expect fun _ => c) c := by
  unfold Dist.expect
  have h1 := Q.eq_symm (Q.sum_rmul μ.support Prod.snd c)
  exact Q.eq_trans h1 (Q.eq_trans (Q.mul_eq_congr μ.sum_one (Q.eq_refl c)) (Q.one_mul c))

theorem Dist.expect_add {α : Type} (μ : Dist α) (f g : α → Q) :
    Q.eq (μ.expect fun x => f x + g x) (μ.expect f + μ.expect g) := by
  unfold Dist.expect
  refine Q.eq_trans (Q.sum_congr fun p _ => Q.mul_add p.2 (f p.1) (g p.1)) ?_
  exact Q.sum_add μ.support (fun p => p.2 * f p.1) (fun p => p.2 * g p.1)

theorem Dist.expect_lmul {α : Type} (μ : Dist α) (c : Q) (f : α → Q) :
    Q.eq (μ.expect fun x => c * f x) (c * μ.expect f) := by
  unfold Dist.expect
  refine Q.eq_trans ?_ (Q.eq_symm (Q.sum_lmul c μ.support (fun p => p.2 * f p.1)))
  exact Q.sum_congr fun p _ =>
    Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
      (Q.eq_trans (Q.mul_eq_congr (Q.mul_comm _ _) (Q.eq_refl _)) (Q.mul_assoc _ _ _))

theorem Dist.expect_sum {α β : Type} (μ : Dist α) (xs : List β) (f : β → α → Q) :
    Q.eq (μ.expect fun o => Q.sum (xs.map fun x => f x o))
         (Q.sum (xs.map fun x => μ.expect (f x))) := by
  unfold Dist.expect
  have h1 : Q.eq (Q.sum (μ.support.map fun p => p.2 * Q.sum (xs.map fun x => f x p.1)))
      (Q.sum (μ.support.map fun p => Q.sum (xs.map fun x => p.2 * f x p.1))) :=
    Q.sum_congr fun p _ => Q.sum_lmul p.2 xs (fun x => f x p.1)
  exact Q.eq_trans h1 (Q.sum_swap μ.support xs (fun p x => p.2 * f x p.1))

private theorem add_lt_of_lt_of_le {a b c d : Q} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  simp only [Q.hlt_eq, Q.hle_eq, Q.hadd_eq, Q.lt, Q.le, Q.add_num, Q.add_den, Int.natCast_mul] at h1 h2 ⊢
  have ha := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos c.den_pos_int d.den_pos_int)
  have hb := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg a.den_nonneg_int b.den_nonneg_int)
  grind

private theorem add_lt_of_le_of_lt {a b c d : Q} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  have := add_lt_of_lt_of_le h2 h1
  exact Q.lt_of_le_of_lt (Q.le_of_eq (Q.add_comm a c))
    (Q.lt_of_lt_of_le this (Q.le_of_eq (Q.add_comm d b)))

/-- Pigeonhole on a finite distribution: if `E[F] ≤ V`, some outcome with positive weight satisfies `F(o) ≤ V`. -/
theorem Dist.exists_le {α : Type} (μ : Dist α) {f : α → Q} {V : Q}
    (h : μ.expect f ≤ V) : ∃ p ∈ μ.support, p.2.pos ∧ f p.1 ≤ V := by
  apply Classical.byContradiction
  intro hn
  have hstrict : ∀ p ∈ μ.support, p.2.pos → V < f p.1 := by
    intro p hp hw
    apply Classical.byContradiction
    intro hnot
    exact hn ⟨p, hp, hw, by
      simp only [Q.hle_eq, Q.le]; simp only [Q.hlt_eq, Q.lt] at hnot; omega⟩
  have hhas_pos : ∃ p ∈ μ.support, p.2.pos := by
    apply Classical.byContradiction
    intro hnone
    have hzero : Q.sum (μ.support.map Prod.snd) ≤ 0 := by
      have hle := Q.sum_mono (xs := μ.support) (f := Prod.snd) (g := fun _ => 0) (fun p hp => by
        have hw0 : 0 ≤ p.2.num := μ.w_nonneg p hp
        have hnp : ¬(0 < p.2.num) := fun hp' => hnone ⟨p, hp, hp'⟩
        simp [Q.le]; omega)
      refine Q.le_trans hle (Q.le_of_eq ?_)
      exact Q.eq_trans (Q.sum_const μ.support 0) (by simp [Q.eq])
    have h1 := Q.le_trans (Q.le_of_eq (Q.eq_symm μ.sum_one)) hzero
    simp [Q.le] at h1
  have hsum_gt : ∀ (l : List (α × Q)),
      (∀ p ∈ l, p.2.nonneg) →
      (∀ p ∈ l, p.2.pos → V < f p.1) →
      (∃ p ∈ l, p.2.pos) →
      Q.sum (l.map fun p => p.2 * V) < Q.sum (l.map fun p => p.2 * f p.1) := by
    intro l hw hgt hex
    induction l with
    | nil => obtain ⟨_, hm, _⟩ := hex; simp at hm
    | cons p l ih =>
      simp only [List.map_cons, Q.sum]
      have hpw := hw p (List.mem_cons_self ..)
      have htail_le : Q.sum (l.map fun q => q.2 * V) ≤ Q.sum (l.map fun q => q.2 * f q.1) :=
        Q.sum_mono fun q hq => by
          by_cases hpq : q.2.pos
          · exact Q.mul_le_mul_of_nonneg_left
              (Q.le_of_lt (hgt q (List.mem_cons_of_mem _ hq) hpq)) (hw q (List.mem_cons_of_mem _ hq))
          · have hz : q.2.num = 0 := by
              have h0 : 0 ≤ q.2.num := hw q (List.mem_cons_of_mem _ hq)
              have hn0 : ¬(0 < q.2.num) := hpq
              omega
            simp [Q.le, hz]
      by_cases hpp : p.2.pos
      · have hlt := hgt p (List.mem_cons_self ..) hpp
        have h1 : p.2 * V < p.2 * f p.1 := by
          simp only [Q.hlt_eq, Q.lt, Q.hmul_eq, Q.mul_num, Q.mul_den, Int.natCast_mul] at hlt ⊢
          have := Int.mul_lt_mul_of_pos_left hlt (Int.mul_pos hpp p.2.den_pos_int)
          grind
        exact add_lt_of_lt_of_le h1 htail_le
      · have hex' : ∃ q ∈ l, q.2.pos := by
          obtain ⟨q, hq, hqp⟩ := hex
          rcases List.mem_cons.mp hq with rfl | hql
          · exact absurd hqp hpp
          · exact ⟨q, hql, hqp⟩
        have hlt := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
          (fun q hq => hgt q (List.mem_cons_of_mem _ hq)) hex'
        have hz : p.2.num = 0 := by
          have h0 : 0 ≤ p.2.num := hpw
          have hn0 : ¬(0 < p.2.num) := hpp
          omega
        have heq : p.2 * V ≤ p.2 * f p.1 := by simp [Q.le, hz]
        exact add_lt_of_le_of_lt heq hlt
  have hgt := hsum_gt μ.support μ.w_nonneg hstrict hhas_pos
  have hV : Q.eq V (Q.sum (μ.support.map fun p => p.2 * V)) :=
    Q.eq_symm (μ.expect_const V)
  have hlt := Q.lt_of_le_of_lt (Q.le_of_eq hV) hgt
  have hc : μ.expect f < μ.expect f := Q.lt_of_le_of_lt h hlt
  simp [Q.lt] at hc

/-- Single-round expectation bound for one test using the exact rational chord inequality. -/
theorem TestSpec.step_expect_le {α : Type} (t : TestSpec) (μ : Dist α)
    {i S : Nat} {bj : Q} (hi : t.b.drop i = bj :: t.b.drop (i + 1))
    (Y : α → Nat)
    (hY_le : ∀ p ∈ μ.support, Y p.1 ≤ t.A)
    (hmean : if t.isUpper then μ.expect (fun o => Q.ofNat (Y o)) ≤ bj
             else bj ≤ μ.expect (fun o => Q.ofNat (Y o))) :
    μ.expect (fun o => t.pot (i + 1) (S + Y o)) ≤ t.pot i S := by
  let rest := t.r ^ S * (t.r.inv t.r_pos) ^ t.theta * Q.prod ((t.b.drop (i + 1)).map t.factor)
  have hrest_pos : rest.pos := t.pot_pos (i + 1) S
  have hrest_nn : rest.nonneg := Int.le_of_lt hrest_pos
  have hpot_eq (o : α) : Q.eq (t.pot (i + 1) (S + Y o)) (rest * t.r ^ Y o) := by
    unfold TestSpec.pot
    have hsplit := Q.pow_add t.r S (Y o)
    refine Q.eq_trans (Q.mul_eq_congr (Q.mul_eq_congr hsplit (Q.eq_refl _)) (Q.eq_refl _)) ?_
    simp only [rest, Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den, Int.natCast_mul]
    grind
  have hE1 : Q.eq (μ.expect fun o => t.pot (i + 1) (S + Y o))
      (rest * μ.expect (fun o => t.r ^ Y o)) :=
    Q.eq_trans (μ.expect_eq_congr fun p _ => hpot_eq p.1)
      (μ.expect_lmul rest (fun o => t.r ^ Y o))
  let slope := (t.r ^ t.A - 1).divNat t.A t.A_pos
  have hchord : μ.expect (fun o => t.r ^ Y o) ≤
      1 + slope * μ.expect (fun o => Q.ofNat (Y o)) := by
    have hpt : ∀ p ∈ μ.support, t.r ^ Y p.1 ≤ 1 + slope * Q.ofNat (Y p.1) := by
      intro p hp
      have hc := chord_q t.r_nonneg t.A_pos (hY_le p hp)
      refine Q.le_trans hc (Q.le_of_eq (Q.add_eq_congr (Q.eq_refl 1) ?_))
      simp only [slope, Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den,
        Q.divNat_num, Q.divNat_den, Q.mkQ_num, Q.mkQ_den, Q.ofNat_num, Q.ofNat_den,
        Int.natCast_mul, Int.natCast_one]; grind
    refine Q.le_trans (μ.expect_mono (g := fun o => 1 + slope * Q.ofNat (Y o)) hpt) (Q.le_of_eq ?_)
    exact Q.eq_trans (μ.expect_add (fun _ => 1) (fun o => slope * Q.ofNat (Y o)))
      (Q.add_eq_congr (μ.expect_const 1) (μ.expect_lmul slope (fun o => Q.ofNat (Y o))))
  have hlin : 1 + slope * μ.expect (fun o => Q.ofNat (Y o)) ≤ t.factor bj := by
    have hslope_eq : Q.eq (slope * bj) ((t.r ^ t.A - 1) * bj.divNat t.A t.A_pos) := by
      simp only [slope, Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den,
        Q.divNat_num, Q.divNat_den, Int.natCast_mul]; grind
    refine Q.le_trans (Q.add_le_add (Q.le_refl 1) ?_)
      (Q.le_of_eq (Q.add_eq_congr (Q.eq_refl 1) hslope_eq))
    obtain ⟨hn, hd⟩ := Q.pow_num_den t.r t.A
    cases hu : t.isUpper
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hmean
      have hnum_le : t.r.num ≤ t.r.den := by
        have := t.r_le_one hu
        simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at this; omega
      have hpow_le : t.r.num ^ t.A ≤ (t.r.den : Int) ^ t.A := by
        have : ∀ k : Nat, t.r.num ^ k ≤ (t.r.den : Int) ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Int.pow_succ, Int.pow_succ]
            exact Int.mul_le_mul ih hnum_le t.r_nonneg (Int.pow_nonneg t.r.den_nonneg_int)
        exact this t.A
      have hsn : slope.num ≤ 0 := by
        simp only [slope, Q.divNat_num, Q.hsub_eq, Q.sub_num, Q.hofNat_eq,
          Q.ofNat_num, Q.ofNat_den, hn, hd, Int.natCast_pow, Int.natCast_one]
        omega
      exact Q.mul_le_mul_of_nonpos_left hmean hsn
    · simp only [hu, ↓reduceIte] at hmean
      have hden_le : (t.r.den : Int) ≤ t.r.num := by
        have := t.r_ge_one hu
        simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at this; omega
      have hpow_le : (t.r.den : Int) ^ t.A ≤ t.r.num ^ t.A := by
        have : ∀ k : Nat, (t.r.den : Int) ^ k ≤ t.r.num ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Int.pow_succ, Int.pow_succ]
            exact Int.mul_le_mul ih hden_le t.r.den_nonneg_int (Int.pow_nonneg t.r_nonneg)
        exact this t.A
      have hsn : slope.nonneg := by
        simp only [slope, Q.nonneg, Q.divNat_num, Q.hsub_eq, Q.sub_num, Q.hofNat_eq,
          Q.ofNat_num, Q.ofNat_den, hn, hd, Int.natCast_pow, Int.natCast_one]
        omega
      exact Q.mul_le_mul_of_nonneg_left hmean hsn
  have hgoal := Q.mul_le_mul_of_nonneg_left (Q.le_trans hchord hlin) hrest_nn
  have hRHS : Q.eq (rest * t.factor bj) (t.pot i S) := by
    unfold TestSpec.pot
    rw [hi, List.map_cons, Q.prod]
    simp only [rest, Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den, Int.natCast_mul]
    grind
  exact Q.le_trans (Q.le_of_eq hE1) (Q.le_trans hgoal (Q.le_of_eq hRHS))

/-- **One common law serves all tests at once** (`short-audit.md` §1 item 1). -/
theorem exists_noninc_outcome {α : Type} (μ : Dist α) {i : Nat}
    (tests : List (TestSpec × Nat × (α → Nat)))
    (hspec : ∀ tr ∈ tests, ∃ bj, tr.1.b.drop i = bj :: tr.1.b.drop (i + 1) ∧
      (∀ p ∈ μ.support, tr.2.2 p.1 ≤ tr.1.A) ∧
      (if tr.1.isUpper then μ.expect (fun o => Q.ofNat (tr.2.2 o)) ≤ bj
       else bj ≤ μ.expect (fun o => Q.ofNat (tr.2.2 o)))) :
    ∃ p ∈ μ.support, p.2.pos ∧
      Q.sum (tests.map fun tr => tr.1.pot (i + 1) (tr.2.1 + tr.2.2 p.1)) ≤
      Q.sum (tests.map fun tr => tr.1.pot i tr.2.1) := by
  apply μ.exists_le (f := fun o => Q.sum (tests.map fun tr => tr.1.pot (i + 1) (tr.2.1 + tr.2.2 o)))
  refine Q.le_trans
    (Q.le_of_eq (μ.expect_sum tests fun tr o => tr.1.pot (i + 1) (tr.2.1 + tr.2.2 o))) ?_
  apply Q.sum_mono
  intro tr htr
  obtain ⟨bj, hi, hY, hmean⟩ := hspec tr htr
  exact tr.1.step_expect_le μ hi tr.2.2 hY hmean

/-- At completion of all rounds, if the summed potential is `< 1`, every test strictly passes. -/
theorem all_pass_of_sum_lt_one (tests : List (TestSpec × Nat)) (R : Nat)
    (hlen : ∀ tr ∈ tests, tr.1.b.length = R)
    (hsum : Q.sum (tests.map fun tr => tr.1.pot R tr.2) < 1) :
    ∀ tr ∈ tests, if tr.1.isUpper then tr.2 < tr.1.theta else tr.1.theta < tr.2 := by
  intro tr htr
  have hle_one : ∀ (l : List (TestSpec × Nat)), tr ∈ l →
      tr.1.pot R tr.2 ≤ Q.sum (l.map fun x => x.1.pot R x.2) := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x l ih =>
      simp only [List.map_cons, Q.sum]
      rcases List.mem_cons.mp hl with rfl | hmem
      · have hnn : (Q.sum (l.map fun y => y.1.pot R y.2)).nonneg :=
          Q.sum_nonneg fun z hz => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
            exact y.1.pot_nonneg R y.2
        exact Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.add_zero _)))
          (Q.add_le_add (Q.le_refl _) (Q.nonneg_iff.mp hnn))
      · have hnn : (x.1.pot R x.2).nonneg := x.1.pot_nonneg R x.2
        exact Q.le_trans (Q.le_of_eq (Q.eq_symm (Q.zero_add _)))
          (Q.add_le_add (Q.nonneg_iff.mp hnn) (ih hmem))
  have hlt : tr.1.pot tr.1.b.length tr.2 < 1 := by
    rw [hlen tr htr]
    exact Q.lt_of_le_of_lt (hle_one tests htr) hsum
  exact tr.1.pass_of_pot_lt_one hlt

/-- **Multi-round deterministic potential theorem** (binary-08.typ / binary-09.typ §3.2). -/
theorem deterministic_schedule {α : Type} (R : Nat) (ts : List TestSpec)
    (hlen : ∀ t ∈ ts, t.b.length = R)
    (inc : Nat → List α → TestSpec → α → Nat)
    (histStep : ∀ (i : Nat) (hist : List α) (_S : TestSpec → Nat),
      i < R →
      ∃ μ : Dist α, ∀ t ∈ ts,
        (∀ p ∈ μ.support, inc i hist t p.1 ≤ t.A) ∧
        (∃ bj, t.b.drop i = bj :: t.b.drop (i + 1) ∧
          (if t.isUpper then μ.expect (fun o => Q.ofNat (inc i hist t o)) ≤ bj
           else bj ≤ μ.expect (fun o => Q.ofNat (inc i hist t o)))))
    (hinit : Q.sum (ts.map fun t => t.pot 0 0) < 1) :
    ∃ (hist : List α) (S : TestSpec → Nat),
      hist.length = R ∧
      ∀ t ∈ ts, if t.isUpper then S t < t.theta else t.theta < S t := by
  have hgo : ∀ i, i ≤ R →
      ∃ (hist : List α) (S : TestSpec → Nat),
        hist.length = i ∧ Q.sum (ts.map fun t => t.pot i (S t)) < 1 := by
    intro i hi
    induction i with
    | zero => exact ⟨[], fun _ => 0, rfl, hinit⟩
    | succ i ih =>
      obtain ⟨hist, S, hlen_h, hpot_lt⟩ := ih (by omega)
      obtain ⟨μ, hμ⟩ := histStep i hist S (by omega)
      let tests := ts.map fun t => (t, S t, inc i hist t)
      have hspec : ∀ tr ∈ tests, ∃ bj, tr.1.b.drop i = bj :: tr.1.b.drop (i + 1) ∧
          (∀ p ∈ μ.support, tr.2.2 p.1 ≤ tr.1.A) ∧
          (if tr.1.isUpper then μ.expect (fun o => Q.ofNat (tr.2.2 o)) ≤ bj
           else bj ≤ μ.expect (fun o => Q.ofNat (tr.2.2 o))) := by
        intro tr htr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htr
        obtain ⟨hY, bj, hdrop, hmean⟩ := hμ t ht
        exact ⟨bj, hdrop, hY, hmean⟩
      obtain ⟨p, _, _, hle⟩ := exists_noninc_outcome μ tests hspec
      have hmap1 : tests.map (fun tr => tr.1.pot (i + 1) (tr.2.1 + tr.2.2 p.1)) =
          ts.map (fun t => t.pot (i + 1) (S t + inc i hist t p.1)) := by
        simp [tests, List.map_map, Function.comp_def]
      have hmap2 : tests.map (fun tr => tr.1.pot i tr.2.1) =
          ts.map (fun t => t.pot i (S t)) := by
        simp [tests, List.map_map, Function.comp_def]
      rw [hmap1, hmap2] at hle
      exact ⟨hist ++ [p.1], fun t => S t + inc i hist t p.1, by simp [hlen_h],
        Q.lt_of_le_of_lt hle hpot_lt⟩
  obtain ⟨hist, S, hlen_h, hpot_lt⟩ := hgo R (Nat.le_refl R)
  refine ⟨hist, S, hlen_h, ?_⟩
  have h := all_pass_of_sum_lt_one (ts.map fun t => (t, S t)) R
    (fun tr htr => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htr; exact hlen t ht)
    (by simpa [List.map_map, Function.comp_def] using hpot_lt)
  intro t ht
  exact h (t, S t) (List.mem_map.mpr ⟨t, ht, rfl⟩)

/-! ## Exact rational factor bounds for initial potential decay -/

/-- Upper test factor bound via Bernoulli (zero `Real.exp`/`Real.log`). -/
theorem upper_factor_bound {A : Nat} (hA : 0 < A) {eps : Q}
    (heps0 : eps.pos) {M : Nat} (hM : 0 < M) {p : Nat} :
    let r := 1 + eps.divNat (4 * A) (by omega)
    let bj := Q.mkQ p M hM
    let u := (r ^ A - 1).divNat M hM
    1 + (r ^ A - 1) * bj.divNat A hA ≤ (1 + u.divNat A hA) ^ p := by
  intro r bj u
  have hr1 : (1 : Q) ≤ r := by
    simp only [r, Q.hle_eq, Q.le, Q.hadd_eq, Q.add_num, Q.add_den,
      Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den]
    have : 0 < eps.num := heps0; omega
  have hrA_ge : (1 : Q) ≤ r ^ A := by
    obtain ⟨hn, hd⟩ := Q.pow_num_den r A
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, hn, hd,
      Int.natCast_pow, Int.natCast_one, Int.one_mul, Int.mul_one]
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hr1
    have hnn : r.nonneg := Int.le_trans r.den_nonneg_int (by omega)
    have : ∀ k : Nat, (r.den : Int) ^ k ≤ r.num ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ]
        exact Int.mul_le_mul ih (by omega) r.den_nonneg_int (Int.pow_nonneg hnn)
    exact this A
  have hu_nn : (u.divNat A hA).nonneg := by
    simp only [u, Q.nonneg, Q.divNat_num, Q.hsub_eq, Q.sub_num, Q.hofNat_eq,
      Q.ofNat_num, Q.ofNat_den]
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hrA_ge
    omega
  refine Q.le_trans (Q.le_of_eq ?_) (bernoulli_add hu_nn p)
  apply Q.add_eq_congr (Q.eq_refl 1)
  simp only [u, bj, Q.eq, Q.hmul_eq, Q.mul_num, Q.mul_den,
    Q.divNat_num, Q.divNat_den, Q.mkQ_num, Q.mkQ_den, Q.ofNat_num, Q.ofNat_den,
    Int.natCast_mul, Int.natCast_one]; grind

/-- Lower test factor bound via Bernoulli (zero `Real.exp`/`Real.log`). -/
theorem lower_factor_bound {A : Nat} (hA : 0 < A) {eps : Q}
    (heps0 : eps.pos) (heps1 : eps ≤ 1) {M : Nat} (hM : 0 < M) {p : Nat} :
    let r := 1 - eps.divNat (4 * A) (by omega)
    let bj := Q.mkQ p M hM
    let u := (1 - r ^ A).divNat M hM
    1 + (r ^ A - 1) * bj.divNat A hA ≤ (1 - u.divNat A hA) ^ p := by
  intro r bj u
  have hr0 : r.nonneg := by
    simp only [r, Q.nonneg, Q.hsub_eq, Q.sub_num, Q.hofNat_eq,
      Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den, Int.natCast_mul]
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at heps1
    have hle : (eps.den : Int) ≤ (eps.den : Int) * A := by
      have h1 : (eps.den : Int) * 1 ≤ (eps.den : Int) * A :=
        Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ A by omega) eps.den_nonneg_int
      omega
    have h4 : (eps.den : Int) * ((4 : Nat) * (A : Int)) = 4 * ((eps.den : Int) * A) := by grind
    rw [h4]; omega
  have hr1 : r ≤ 1 := by
    simp only [r, Q.hle_eq, Q.le, Q.hsub_eq, Q.sub_num, Q.sub_den,
      Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Q.divNat_num, Q.divNat_den]
    have : 0 < eps.num := heps0; omega
  have hrA_le : r ^ A ≤ 1 := by
    obtain ⟨hn, hd⟩ := Q.pow_num_den r A
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, hn, hd,
      Int.natCast_pow, Int.natCast_one, Int.one_mul, Int.mul_one]
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hr1
    have : ∀ k : Nat, r.num ^ k ≤ (r.den : Int) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ]
        exact Int.mul_le_mul ih (by omega) hr0 (Int.pow_nonneg r.den_nonneg_int)
    exact this A
  have hu0 : (u.divNat A hA).nonneg := by
    simp only [u, Q.nonneg, Q.divNat_num, Q.hsub_eq, Q.sub_num, Q.hofNat_eq,
      Q.ofNat_num, Q.ofNat_den]
    simp only [Q.hle_eq, Q.le, Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den] at hrA_le
    omega
  have hu1 : u.divNat A hA ≤ 1 := by
    simp only [u, Q.hle_eq, Q.le, Q.divNat_num, Q.divNat_den, Q.hsub_eq, Q.sub_num, Q.sub_den,
      Q.hofNat_eq, Q.ofNat_num, Q.ofNat_den, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    have hMA : (1 : Int) ≤ (M : Int) * A := by
      have : 1 ≤ M * A := Nat.mul_pos hM hA; omega
    have hrA_nn : 0 ≤ (r ^ A).num := Q.pow_nonneg hr0 A
    have hge := Int.mul_le_mul_of_nonneg_left hMA (r ^ A).den_nonneg_int
    rw [Int.mul_one] at hge
    have hassoc : (r ^ A).den * M * A = (r ^ A).den * ((M : Int) * A) := by ac_rfl
    rw [hassoc]; omega
  refine Q.le_trans (Q.le_of_eq ?_) (bernoulli_sub hu0 hu1 p)
  apply Q.add_eq_congr (Q.eq_refl 1)
  simp only [u, bj, Q.eq, Q.hsub_eq, Q.hmul_eq, Q.neg_num, Q.neg_den,
    Q.sub_num, Q.sub_den, Q.mul_num, Q.mul_den, Q.divNat_num, Q.divNat_den,
    Q.mkQ_num, Q.mkQ_den, Q.ofNat_num, Q.ofNat_den, Int.natCast_mul, Int.natCast_one]; grind

end
end FanIn.Binary
