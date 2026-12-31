import SdPaths

/-! Finite signed digit labels, scaled approximations and composition. -/

namespace Shift.Depth

def code (neg : Bool) (p : Nat) : Nat := if neg then 2*p+2 else 2*p+1

/-- Positive labels 1 to 2h give the two signs at each exponent below h. -/
def digit (i : Nat) : Int :=
  signed (decide ((i-1)%2 = 1)) (2^((i-1)/2))

theorem digit_code (s : Bool) (p : Nat) :
    digit (code s p) = signed s (2^p) := by
  cases s with
  | false =>
    have e : (2*p+1-1)/2 = p := by omega
    have t : ¬ (2*p+1-1)%2 = 1 := by omega
    simp only [code, Bool.false_eq_true, ↓reduceIte,digit,t,e,decide_false]
  | true =>
    have e : (2*p+2-1)/2 = p := by omega
    have t : (2*p+2-1)%2 = 1 := by omega
    simp only [code, ↓reduceIte,digit,t,e,decide_true]

def val (l : List Nat) := (l.map digit).sum

@[simp] theorem val_nil : val [] = 0 := rfl

theorem val_append (a b : List Nat) : val (a ++ b) = val a + val b := by
  simp [val]

theorem val_code (s : Bool) (p : Nat) : val [code s p] = signed s (2^p) := by
  simp [val,digit_code]

theorem p2pos (n : Nat) : (0:Int) < 2^n := Int.pow_pos (by decide)

theorem p2mono {a b : Nat} (h : a ≤ b) : (2:Int)^a ≤ 2^b := by
  have g := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [Int.natCast_pow,Int.natCast_pow] at g
  exact g

def valid (h : Nat) (l : List Nat) : Prop := ∀ i ∈ l, 0 < i ∧ i ≤ 2*h

theorem valid_code {p h : Nat} (s : Bool) (lt : p < h) :
    valid h [code s p] := by
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  cases s <;> simp [code] <;> omega

/-- z is represented at integer scale u by labels l, a multiple m of
2^h, and a residual. Each available but unused label allows one extra
unit of error. The slack e is reserved for all low-turn paths. -/
structure Approx (h n : Nat) (u e z : Int) (l : List Nat) (m : Int) : Prop where
  len : l.length ≤ n
  ok : valid h l
  lower : (val l + m*2^h) * u - z ≤ ((n:Int)-l.length)*u + e
  upper : z - (val l + m*2^h) * u ≤ ((n:Int)-l.length)*u + e

variable {h n b : Nat} {u e f z w m k : Int} {l t : List Nat}

theorem Approx.join (p : Approx h n u e z l m) (q : Approx h b u f w t k) :
    Approx h (n+b) u (e+f) (z+w) (l++t) (m+k) := by
  constructor
  · simpa only [List.length_append] using Nat.add_le_add p.len q.len
  · intro i mem
    rcases List.mem_append.mp mem with a|a
    · exact p.ok i a
    exact q.ok i a
  · have hp := p.lower
    have hq := q.lower
    rw [val_append,List.length_append,Int.natCast_add,Int.natCast_add]
    simp only [Int.add_mul,Int.sub_mul] at hp hq ⊢
    omega
  have hp := p.upper
  have hq := q.upper
  rw [val_append,List.length_append,Int.natCast_add,Int.natCast_add]
  simp only [Int.add_mul,Int.sub_mul] at hp hq ⊢
  omega

theorem Approx.exact (ul : 0 ≤ u) (el : 0 ≤ e) (len : l.length ≤ n)
    (ok : valid h l) (eq : z = (val l + m*2^h) * u) :
    Approx h n u e z l m := by
  have nn := Int.mul_nonneg (show (0:Int) ≤ n - (l.length:Int) by omega) ul
  exact ⟨len,ok,by omega,by omega⟩

theorem Approx.small (h n : Nat)
    (lo : -z ≤ (n:Int)*u + e) (hi : z ≤ (n:Int)*u + e) :
    Approx h n u e z [] 0 := by
  constructor
  · simp
  · simp [valid]
  · simpa using lo
  simpa using hi

end Shift.Depth
