import FtThreeGates

namespace Fixed.Ratios
open Four

/-- A bound on the three literal letters, independent of the number
    of tests. The second bound is on their odd parts. -/
def Small (B : Book) (cap : Nat) :=
  ∀ i, ∃ (k : Nat) (a : Int), k ≤ cap ∧ a%2=1 ∧ a.natAbs < 2^cap ∧
    weight (B.words i) = 2^k*a

private def signed (s : Bool) (a : Int) := if s then a else -a

private theorem sign_shift (s : Shift) (k : Nat) (a : Int) :
    s.weight * (2^k*a) = signed s.sign a * 2^(s.n+k) := by
  simp only [Shift.weight,signed,Int.pow_add]
  split
  · ac_rfl
  · rw [Int.neg_mul,Int.neg_mul];congr 1;ac_rfl

private theorem s_odd {a : Int} (ha : a%2=1) (s : Bool) : signed s a%2=1 := by
  cases s <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem s_abs (a : Int) (s : Bool) : (signed s a).natAbs = a.natAbs := by
  cases s <;> simp [signed]

theorem Decode.encodes {P : Pair} {x : Int} {B : Book} {cap : Nat}
    (h : Decode B P x) (small : Small B cap) : Encodes x P.exp cap := by
  obtain ⟨a,b,r,_,g,eq⟩ := h
  obtain ⟨i,u,hi,hu,pu,eu⟩ := small P.left
  obtain ⟨j,v,hj,hv,pv,ev⟩ := small P.right
  rw [eu,ev,sign_shift,sign_shift] at eq
  by_cases sr : r.sign = true
  · simp only [Shift.weight,sr,ite_true] at eq
    refine ⟨signed a.sign u,signed b.sign v,i,j,a.n+i,b.n+j,r.n,
      s_odd hu _,s_odd hv _,by rw [s_abs];exact pu,by rw [s_abs];exact pv,
      hi,hj,?_,by omega⟩
    rw [Int.mul_comm,←eq]
  · simp only [Shift.weight,sr,Bool.false_eq_true,ite_false,Int.neg_mul] at eq
    refine ⟨-signed a.sign u,-signed b.sign v,i,j,a.n+i,b.n+j,r.n,
      ?_,?_,by rw [Int.natAbs_neg,s_abs];exact pu,by rw [Int.natAbs_neg,s_abs];exact pv,
      hi,hj,?_,by omega⟩
    · have := s_odd hu a.sign;omega
    · have := s_odd hv b.sign;omega
    · rw [Int.neg_mul,Int.neg_mul,Int.mul_comm x]
      omega

/-- This type describes the actual integer variable gates and all
    three tests at each step, after the slot readout has forced their
    types. There is no hypothesis on the intermediate exponents. -/
structure ArrayData (B : Book) (d : List Int) (m : Nat) where
  a : Axis
  b : Axis
  c : Axis
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  A : Int
  Bv : Int
  C : Int
  smallA : Dyadic A (weight (B.words a))
  smallB : Dyadic Bv (weight (B.words b))
  smallC : Dyadic C (weight (B.words c))
  u : Pair
  v : Pair
  w : Pair
  U : Int
  V : Int
  W : Int
  pairU : Decode B u U
  pairV : Decode B v V
  pairW : Decode B w W
  inventory : u.exp.natAbs + v.exp.natAbs + w.exp.natAbs = 1
  distinct : ∀ i, u.present i ∨ w.present i
  D : Int
  marker : Dyadic D (weight d)
  X : Nat → Int
  Y : Nat → Int
  Z : Nat → Int
  init : X 0 = U
  xgate : ∀ i < m, Gate A (if i%2 = 0 then C else Bv) (X (i+1))
  ygate : ∀ i < m, Gate A (if i%2 = 0 then C else Bv) (Y i)
  zgate : ∀ i < m, Gate (if i%2 = 0 then Bv else C) (if i%2 = 0 then C else Bv) (Z i)
  first : ∀ i < m, ∃ t, Checked (X i) (Y i) W D t ∧ Dyadic t (weight d)
  second : ∀ i < m, ∃ t, Checked (Y i) (Z i) (if i%2=0 then U else V) D t ∧ Dyadic t (weight d)
  third : ∀ i < m, ∃ t, Checked (X i) (Z i) (X (i+1)) D t ∧ Dyadic t (weight d)

end Fixed.Ratios
