import SkGridBase

namespace Single.Grid
variable {n i j k l:Nat}

/-- Explicit ordered difference ruler on the indices 0 through n−1. -/
def ruler (n i:Nat) := 2*(n*n)*i+i*i

theorem ruler_zero (n:Nat) : ruler n 0=0:=by simp [ruler]

theorem square_bound (h:i<n) : i*i<n*n:=by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left i (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (by omega))

theorem ruler_bound (h:i<n) : ruler n i < 2*(n*n)*n:=by
  have sq:=square_bound h
  have mul:=Nat.mul_le_mul_left (2*(n*n)) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at mul
  unfold ruler
  omega

theorem ruler_increasing (h:i<j) (m:j<n) : ruler n i<ruler n j:=by
  have:=square_bound (Nat.lt_trans h m)
  have mul:=Nat.mul_le_mul_left (2*(n*n)) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at mul
  unfold ruler
  omega

/-- Equality of the sum and the sum of squares determines an unordered
    pair. Integer subtraction here has no truncation. -/
theorem pair_squares (eq:i+l=k+j) (sq:i*i+l*l=k*k+j*j) :
    (i=j ∧ k=l) ∨ (i=k ∧ j=l):=by
  have same:(l:Int)=k+j-i:=by omega
  have quad:(i:Int)*i+(l:Int)*l=(k:Int)*k+(j:Int)*j:=by
    simpa only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] using congrArg Int.ofNat sq
  rw [same] at quad
  have zero:((i:Int)-j)*((i:Int)-k)=0:=by
    have : 2*(((i:Int)-j)*((i:Int)-k))=0:=by grind
    omega
  have:=Int.mul_eq_zero.mp zero
  omega

theorem ruler_diff (n:Nat) : UniqueDifferences n (ruler n):=by
  intro i j k l li lj lk ll eq
  have:=square_bound li;have:=square_bound lj
  have:=square_bound lk;have:=square_bound ll
  unfold ruler at eq
  have code:2*(n*n)*(i+l)+(i*i+l*l)=2*(n*n)*(k+j)+(k*k+j*j):=by
    rw [Nat.mul_add,Nat.mul_add];omega
  obtain ⟨s,q⟩:=split code (by omega) (by omega)
  exact pair_squares s q

/-- Coordinates for any simple row incidence pattern.  Both scales and
    the quadratic rulers are explicit polynomial-size integers. -/
def explicit (rows cols:Nat) (edge:Nat→Nat→Prop)
    (simple:SimpleRows rows cols edge) : Grid where
  rows := rows
  cols := cols
  rowMark := ruler rows
  colMark := ruler cols
  scale := 4*(cols*cols)*cols+1
  edge := edge
  rowDiff := ruler_diff rows
  colDiff := ruler_diff cols
  wide := by
    intro c hc
    have:=ruler_bound hc
    rw [show 4*(cols*cols)*cols=2*(2*(cols*cols)*cols) by grind]
    omega
  simple := simple

theorem explicit_zero (rows cols:Nat) (edge:Nat→Nat→Prop)
    (simple:SimpleRows rows cols edge) : (explicit rows cols edge simple).point 0 0=0:=by
  simp [point,explicit,ruler_zero]

theorem explicit_bound {rows cols:Nat} {edge:Nat→Nat→Prop}
    (simple:SimpleRows rows cols edge) (hi:i<rows) (hj:j<cols) :
    (explicit rows cols edge simple).point i j <
      3*((4*(cols*cols)*cols+1)*(2*(rows*rows)*rows)):=by
  let G:=explicit rows cols edge simple
  have high:G.rowMark i+1≤2*(rows*rows)*rows:=ruler_bound hi
  have wide:=G.wide j hj
  have mul:=Nat.mul_le_mul_left G.scale high
  rw [Nat.mul_succ] at mul
  change 3*(G.scale*G.rowMark i+G.colMark j)<3*(G.scale*(2*(rows*rows)*rows))
  omega

#print axioms ruler_diff
#print axioms explicit_bound
end Single.Grid
