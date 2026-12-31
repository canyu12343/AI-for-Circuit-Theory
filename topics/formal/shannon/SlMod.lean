import Std
namespace Shift.Count

def modulus (n : Nat) : Int := 2^n - 1

def EqR (n : Nat) (x y : Int) : Prop := x % modulus n = y % modulus n
variable {n : Nat} {x y z a b : Int}

@[refl] theorem EqR.refl (x : Int) : EqR n x x := rfl

theorem EqR.symm (h : EqR n x y) : EqR n y x := Eq.symm h

theorem EqR.trans (h : EqR n x y) (k : EqR n y z) : EqR n x z := Eq.trans h k

theorem EqR.mul (h : EqR n x y) (k : EqR n a b) : EqR n (x*a) (y*b) := by
  unfold EqR at *
  rw [Int.mul_emod x, h, k, ← Int.mul_emod]

theorem EqR.add (h : EqR n x y) (k : EqR n a b) : EqR n (x+a) (y+b) := by
  unfold EqR at *
  rw [Int.add_emod x, h, k, ← Int.add_emod]

theorem period (n : Nat) : EqR n (2^n) 1 := by
  unfold EqR
  have h : 1 + modulus n * 1 = 2^n := by simp [modulus]; omega
  exact h ▸ Int.add_mul_emod_self_left 1 (modulus n) 1

theorem pow_period (n k : Nat) : EqR n (2^(n*k)) 1 := by
  induction k with
  | zero => simp [EqR]
  | succ k ih =>
    rw [Nat.mul_succ,Int.pow_add]
    have h := ih.mul (period n)
    simpa using h

theorem norm_exp (n k : Nat) : EqR n (2^k) (2^(k%n)) := by
  have h := (pow_period n (k/n)).mul (EqR.refl ((2:Int)^(k%n)))
  rw [← Int.pow_add, Nat.div_add_mod, Int.one_mul] at h
  exact h

def invIndex (n k : Nat) := n - k%n

theorem inv_pow (hp : 0 < n) (k : Nat) :
    EqR n (2^(invIndex n k + k)) 1 := by
  rw [Int.pow_add]
  refine ((EqR.refl _).mul (norm_exp n k)).trans ?_
  rw [← Int.pow_add, invIndex, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt k hp))]
  exact period n

def sign (s : Bool) : Int := if s then -1 else 1

def scale (s : Bool) (p : Nat) (x : Int) := sign s * (2 ^ p * x)

theorem no_scale (x : Int) : scale false 0 x = x := by simp [scale,sign]

theorem double_scale (s t : Bool) (p q : Nat) (x : Int) :
    scale s p (scale t q x) = scale (s ^^ t) (p+q) x := by
  cases s <;> cases t <;> simp [scale, sign, Int.pow_add, Int.mul_assoc, Int.mul_neg]

theorem EqR.scale (h : EqR n x y) (s : Bool) (p : Nat) :
    EqR n (Shift.Count.scale s p x) (Shift.Count.scale s p y) :=
  (EqR.refl _).mul ((EqR.refl _).mul h)

theorem scale_cut (n p : Nat) (s : Bool) (x : Int) :
    EqR n (scale s p x) (scale s (p%n) x) :=
  (EqR.refl _).mul ((norm_exp n p).mul (EqR.refl _))

theorem scale_cancel (hp : 0 < n) (s : Bool) (p : Nat) (x : Int) :
    EqR n (scale s (invIndex n p) (scale s p x)) x := by
  rw [double_scale]
  have h := (inv_pow hp p).mul (EqR.refl x)
  simpa [scale,sign] using h

end Shift.Count
