import Std
/- Automated check of the exact algebraic model of positive odd fundamentals.
   All operands below are coefficients multiplying the same input.
   Exponents are unbounded in the exclusion direction. -/
namespace WordBits
set_option maxHeartbeats 1000000

def M (i:Nat):Int:=(2:Int)^i-1
def InBand (a i:Nat) : Prop := a≤i ∧ i<2*a ∧ i%2=0
def InPool (a:Nat) (t:Int) := t=1 ∨ ∃i,InBand a i ∧ t=M i

inductive Op where | plus | minusR | minusL
  deriving DecidableEq, Repr

structure Cell where
  x : Int
  y : Int
  p : Nat
  r : Nat
  op : Op
  z : Int
  deriving DecidableEq, Repr

def Op.apply (op:Op) (u v:Int) :=
  match op with
  | .plus=>u+v
  | .minusR=>u-v
  | .minusL=>v-u

def Cell.ok (c:Cell) :=
  (0<c.p ∧ c.r=0 ∨ c.p=0 ∧ 0<c.r) ∧
  0<c.z ∧ c.z%2=1 ∧ c.op.apply (2^c.p*c.x) c.y=2^c.r*c.z

abbrev Net := List Cell
def labels (g:Net) := g.map Cell.z
inductive Legal : Net→Prop where
 | base : Legal []
 | step {c:Cell} {t:Net} : Legal t → c.x∈1::labels t → c.y∈1::labels t →
    c.ok → Legal (c::t)

def Fits (g:Net) (w:Nat) :=
  ∀c∈g, c.z<2^w ∧ c.p≤w ∧ c.r≤w ∧ 2^c.p*c.x<2^(w+1) ∧ 2^c.r*c.z<2^(w+1)

def Solves (g:Net) (ts:List Int) := Legal g ∧ ts⊆1::labels g

def direct (i:Nat):Cell:=⟨1,1,i,0,.minusR,M i⟩
def helper:Cell:=⟨1,1,1,0,.plus,3⟩
def extend (i:Nat):Cell:=⟨3,M i,i,0,.plus,M (i+2)⟩

variable {a i j k p:Nat}
theorem pos (k:Nat) : 0<(2:Int)^k := Int.pow_pos (by decide)
theorem up (h:i≤j) : (2:Int)^i≤2^j := by
  rcases Nat.eq_or_lt_of_le h with rfl|e
  · exact Int.le_refl _
  exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) e)
theorem inj (e:(2:Int)^i=2^j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|e|r
  · have :=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) l;omega
  · exact e
  have :=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) r;omega
theorem large (h:2≤i) : 3≤M i:=by have:=up h;unfold M;omega
theorem odd (h:1≤i) : M i%2=1:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [M,Int.pow_add];omega

theorem odd_cancel {x y:Int} (ox:x%2=1) (oy:y%2=1)
    (e:2^i*x=2^j*y) : i=j ∧ x=y := by
  have same : i=j := by
    rcases Nat.lt_trichotomy i j with l|e|r
    · obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le (show i+1≤j by omega)
      rw [ht,Nat.add_assoc,Int.pow_add,Int.mul_assoc] at e
      have :=(Int.mul_eq_mul_left_iff (Int.ne_of_gt (pos i))).mp e
      rw [Int.pow_add,Int.mul_assoc] at this;omega
    · exact e
    obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le (show j+1≤i by omega)
    rw [ht,Nat.add_assoc,Int.pow_add,Int.mul_assoc] at e
    have :=(Int.mul_eq_mul_left_iff (Int.ne_of_gt (pos j))).mp e
    rw [Int.pow_add,Int.mul_assoc] at this;omega
  subst j
  exact ⟨rfl,(Int.mul_eq_mul_left_iff (Int.ne_of_gt (pos i))).mp e⟩

theorem residue (hi:i%2=0) : ∃k:Int,M i=3*k := by
  induction i using Nat.strongRecOn with
  | ind i ih=>
    by_cases e:i=0
    · subst i;exact ⟨0,rfl⟩
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤i by omega)
    obtain ⟨k,ek⟩:=ih j (by omega) (by omega)
    refine ⟨4*k+1,?_⟩
    rw [M] at ek
    rw [M,Int.pow_add]
    omega

theorem nonresidue (p:Nat) : (2:Int)^p%3≠0:=by
  induction p with
  | zero=>decide
  | succ p ih=>rw [Int.pow_succ];omega

end WordBits
