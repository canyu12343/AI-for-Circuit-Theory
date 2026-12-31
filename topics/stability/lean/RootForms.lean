import RootArithmetic

/-!
Concrete semantics. A Laurent polynomial is a finite list of signed rational
monomials, with arbitrary integer exponents, collisions and cancellations
allowed. Equality of polynomials means equality at each exponent.
-/

namespace RootThree

abbrev Seq := Int → Rat

structure Mon where
  r : Rat
  s : Int
  deriving Repr

namespace Mon

instance : Mul Mon := ⟨fun f g => ⟨f.r * g.r, f.s + g.s⟩⟩
instance : One Mon := ⟨⟨1, 0⟩⟩

@[simp] theorem mul_r (f g : Mon) : (f*g).r = f.r*g.r := rfl
@[simp] theorem mul_s (f g : Mon) : (f*g).s = f.s+g.s := rfl
@[simp] theorem one_r : (1:Mon).r = 1 := rfl
@[simp] theorem one_s : (1:Mon).s = 0 := rfl

theorem mul_comm (f g : Mon) : f*g = g*f := by
  show Mon.mk _ _ = Mon.mk _ _
  rw [Rat.mul_comm, Int.add_comm]

theorem mul_assoc (f g h : Mon) : f * g * h = f * (g * h) := by
  show Mon.mk ((f.r * g.r) * h.r) ((f.s + g.s) + h.s) =
    Mon.mk (f.r * (g.r * h.r)) (f.s + (g.s + h.s))
  rw [Rat.mul_assoc, Int.add_assoc]

theorem mul_left_comm (f g h : Mon) : f * (g*h) = g * (f*h) := by
  rw [← mul_assoc, mul_comm f g, mul_assoc]

theorem one_mul (f : Mon) : 1*f = f := by
  show Mon.mk (1*f.r) (0+f.s) = f
  rw [Rat.one_mul, Int.zero_add]

theorem mul_one (f : Mon) : f*1 = f := by rw [mul_comm, one_mul]

def test (f : Mon) (w : Seq) : Rat := f.r * w f.s

def act (f : Mon) (v : Seq) : Seq := fun n => f.r * v (n+f.s)

def scale (a : Rat) (v : Seq) : Seq := fun n => a * v n

theorem act_mul (f g : Mon) (v : Seq) : (f*g).act v = f.act (g.act v) := by
  funext n
  simp only [act, mul_r, mul_s, Rat.mul_assoc, Int.add_assoc]

theorem act_scale (f : Mon) (a : Rat) (v : Seq) :
    f.act (scale a v) = scale a (f.act v) := by
  funext n
  simp only [act, scale]
  grind only

end Mon

abbrev Poly := List Mon

namespace Poly

def test : Poly → Seq → Rat
  | [], _ => 0
  | f::p, w => f.test w + test p w

def atExp (i : Int) : Seq := fun j => if j = i then 1 else 0

def coeff (p : Poly) (i : Int) : Rat := test p (atExp i)

def product (p q : Poly) : Poly := p.flatMap (fun f => q.map (fun g => f*g))

def Equal (p q : Poly) : Prop := ∀ i : Int, coeff p i = coeff q i

def erase (w : Seq) (i : Int) : Seq := fun j => if j = i then 0 else w j

theorem split (p : Poly) (w : Seq) (i : Int) :
    test p w = test p (erase w i) + w i * coeff p i := by
  unfold coeff
  induction p with
  | nil => simp [test, Rat.mul_zero, Rat.add_zero]
  | cons m p ih =>
    simp only [test, Mon.test] at *
    rw [ih]
    simp only [erase, atExp] at *
    split <;> grind only

theorem Equal.testEq {p q : Poly} (h : Equal p q) (w : Seq) :
    test p w = test q w := by
  suffices general : ∀ (xs : List Int) (v : Seq),
      (∀ m ∈ p, v m.s ≠ 0 → m.s ∈ xs) →
      (∀ m ∈ q, v m.s ≠ 0 → m.s ∈ xs) →
      test p v = test q v by
    apply general (p.map Mon.s ++ q.map Mon.s) w
    · exact fun m hm _ => List.mem_append_left _ (List.mem_map.mpr ⟨m,hm,rfl⟩)
    · exact fun m hm _ => List.mem_append_right _ (List.mem_map.mpr ⟨m,hm,rfl⟩)
  intro xs
  induction xs with
  | nil =>
    intro v hp hq
    have z : ∀ y : Poly, (∀ m ∈ y, v m.s ≠ 0 → m.s ∈ ([] : List Int)) → test y v = 0 := by
      intro y
      induction y with
      | nil => intro; rfl
      | cons m p ih =>
        intro h'
        have e : v m.s = 0 := by
          by_cases hm : v m.s = 0
          · exact hm
          exact False.elim (List.not_mem_nil (h' m List.mem_cons_self hm))
        have d := ih (fun n hn => h' n (List.mem_cons_of_mem m hn))
        simp only [test, Mon.test, e, Rat.mul_zero, d, Rat.add_zero]
    rw [z p hp, z q hq]
  | cons i xs ih =>
    intro v hp hq
    have step : ∀ y : Poly, (∀ m ∈ y, v m.s ≠ 0 → m.s ∈ i::xs) →
        ∀ m ∈ y, erase v i m.s ≠ 0 → m.s ∈ xs := by
      intro y hy m hm hn
      unfold erase at hn
      split at hn
      · contradiction
      · exact (List.mem_cons.mp (hy m hm hn)).resolve_left (by assumption)
    rw [split p v i, split q v i, h i, ih _ (step p hp) (step q hq)]

end Poly

def R0 (f g h k : Mon) : Poly := [1, f*k, g*k, f*g*h]
def R1 (f g h k : Mon) : Poly := [f, g, h, f*g*k]
def R2 (f g h k : Mon) : Poly := [f*g, f*h, g*h, k]

/-- The explicit coefficientwise identity R₁² = R₀R₂. -/
def Identity (f g h k : Mon) : Prop :=
  Poly.Equal (Poly.product (R1 f g h k) (R1 f g h k))
    (Poly.product (R0 f g h k) (R2 f g h k))

/-- Multiplication order chosen so that f acts first on a sequence, g last. -/
def expanded (f g h k : Mon) (T : Mon → Rat) : Rat :=
  T (f*f) + T (g*f) + T (h*f) + T (g*k*f*f) +
  T (g*g) + T (g*h) + T (g*g*k*f) + T (h*h) + T (g*g*k*k*f*f)
  - T k - T (g*h*k*f) - T (h*k*f*f) - T (k*k*f) - T (g*g*h*k)
  - T (g*k*k) - T (g*g*h*f*f) - T (g*h*h*f*f) - T (g*g*h*h*f)

def Vanishes (f g h k : Mon) : Prop := ∀ w : Seq, expanded f g h k (fun x => x.test w) = 0

theorem expand_check (f g h k : Mon) (w : Seq) :
    Poly.test (Poly.product (R1 f g h k) (R1 f g h k)) w -
      Poly.test (Poly.product (R0 f g h k) (R2 f g h k)) w =
        expanded f g h k (fun x => x.test w) := by
  simp only [Poly.product, R0, R1, R2, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, Poly.test, expanded,
    Mon.mul_left_comm, Mon.mul_comm, Mon.mul_one]
  grind only

theorem Identity.vanishes {f g h k : Mon} (p : Identity f g h k) : Vanishes f g h k := by
  intro w
  rw [← expand_check, Poly.Equal.testEq p w]
  grind only

theorem Vanishes.swap {f g h k : Mon} (p : Vanishes f g h k) : Vanishes g f h k := by
  intro w
  have y := p w
  simp only [expanded, Mon.mul_left_comm, Mon.mul_comm] at y ⊢
  grind only

theorem Vanishes.sample {f g h k : Mon} (p : Vanishes f g h k)
    (v w : Seq) (n : Int) :
    expanded f g h k (fun m => w m.s * m.act v n) = 0 := by
  let u : Seq := fun x => w x * v (n+x)
  have h₀ : (fun m : Mon => w m.s * m.act v n) = fun m => m.test u := by
    funext m
    simp only [Mon.act, Mon.test, u]
    grind only
  rw [h₀]
  exact p u

end RootThree
