import Std

/- Exact two's-complement bit functions of polynomials at powers of two.
   No circuit restrictions are needed for the wire-replication lemma.
   d is the number of payload bits, i.e. the input has width d+1. -/
namespace SpacedBits
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

abbrev Word := List Int
abbrev Wire := Int → Int
def fits (d : Nat) (x : Int) := -(2:Int)^d ≤ x ∧ x < (2:Int)^d
def height (p : Word) (M : Nat) := ∀ c∈p, c.natAbs ≤ M
def cut (d M : Nat) := d+(M.log2+1)
def bit (z : Int) (i : Nat) := (z/(2:Int)^i)%2

def eval (N : Nat) : Word → Int
  | [] => 0
  | c::p => c + (2:Int)^N * eval N p

inductive Carry
  | idle | neg | pos
  deriving DecidableEq

def Carry.val : Carry → Int → Int
  | .idle,_ => 0
  | .neg,x => if x<0 then -1 else 0
  | .pos,x => if 0<x then -1 else 0

def advance (a : Carry) (c : Int) : Carry :=
  if 0<c then .neg else if c<0 then .pos else a

def output (a : Carry) (p : Word) (N i : Nat) : Wire :=
  fun x => bit (eval N p*x + a.val x) i

def same (d : Nat) (f g : Wire) := ∀ x, fits d x → f x = g x

variable {d M i j k N R : Nat} {c x z : Int} {a : Carry} {p : Word}

theorem positive (i : Nat) : 0 < (2:Int)^i := Int.pow_pos (by decide)

theorem pow_cast (i : Nat) : (2:Int)^i=↑((2:Nat)^i) := by
  rw [Int.natCast_pow];rfl

theorem up (h : i≤j) : (2:Int)^i ≤ 2^j := by
  rw [pow_cast i,pow_cast j]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem in_payload (t : fits d x) : x.natAbs ≤ 2^d := by
  unfold fits at t
  rw [pow_cast d] at t
  omega

theorem one_more (d M : Nat) : M*2^d < 2^(cut d M) := by
  rw [cut,Nat.pow_add,Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide))

theorem carry_range (a : Carry) (x : Int) : -1 ≤ a.val x ∧ a.val x ≤ 0 := by
  cases a <;> simp only [Carry.val] <;> first | omega | split <;> omega

theorem digit_room (ac : c.natAbs≤M) (t : fits d x) (a : Carry)
    (wide : cut d M≤N) :
    -(2:Int)^N ≤ c*x+a.val x ∧ c*x+a.val x < (2:Int)^N := by
  have sm : (c*x).natAbs < 2^N := by
    rw [Int.natAbs_mul]
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul ac (in_payload t)) (one_more d M))
      (Nat.pow_le_pow_right (by decide) wide)
  have := carry_range a x
  rw [pow_cast N]
  omega

theorem floor_small (bound : -(2:Int)^N ≤ z ∧ z < (2:Int)^N) :
    z/(2:Int)^N = if z<0 then -1 else 0 := by
  split
  · exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
  apply (Int.ediv_eq_iff_of_pos (positive N)).mpr
  rw [Int.zero_mul,Int.zero_add]
  omega

theorem choose_carry (a : Carry) (x c : Int) :
    (if c*x+a.val x<0 then (-1:Int) else 0)=(advance a c).val x := by
  have h:=carry_range a x
  have zero : a.val 0=0 := by cases a <;> simp [Carry.val]
  by_cases pp : 0<c
  · rw [advance,ite_eq_left pp,Carry.val]
    by_cases px : x<0
    · have:=Int.mul_neg_of_pos_of_neg pp px
      rw [ite_eq_left px,ite_eq_left (by omega)]
    by_cases eq : x=0
    · subst x
      rw [Int.mul_zero,zero];decide
    have:=Int.mul_pos pp (show 0<x by omega)
    rw [ite_eq_right px,ite_eq_right (by omega)]
  by_cases nn : c<0
  · rw [advance,ite_eq_right pp,ite_eq_left nn,Carry.val]
    by_cases nx : 0<x
    · have:=Int.mul_neg_of_neg_of_pos nn nx
      rw [ite_eq_left nx,ite_eq_left (by omega)]
    by_cases eq : x=0
    · subst x
      rw [Int.mul_zero,zero];decide
    have:=Int.mul_pos_of_neg_of_neg nn (show x<0 by omega)
    rw [ite_eq_right nx,ite_eq_right (by omega)]
  have e:c=0:=by omega
  subst c
  rw [Int.zero_mul,Int.zero_add,show advance a 0=a by simp [advance]]
  split <;> omega

theorem bit_sign (ac : c.natAbs≤M) (t : fits d x) (a : Carry) (wide : cut d M≤N) :
    bit (c*x+a.val x) N=(advance a c).val x%2 := by
  rw [bit,floor_small (digit_room ac t a wide),choose_carry]

theorem low_bit (less : i<N) (u v : Int) :
    bit (u+2^N*v) i=bit u i := by
  obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le (show i+1≤N by omega)
  rw [e,Int.pow_add,Int.pow_succ,Int.mul_assoc,Int.mul_assoc]
  unfold bit
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt (positive i)),Int.add_mul_emod_self_left]

theorem high_bit (u v : Int) (N j : Nat) :
    bit (u+2^N*v) (N+j)=bit (u/2^N+v) j := by
  unfold bit
  rw [Int.pow_add,←Int.ediv_ediv_of_nonneg (Int.le_of_lt (positive N)),
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt (positive N))]

theorem low (a : Carry) (p : Word) (less : i<N) (c x : Int) :
    output a (c::p) N i x=bit (c*x+a.val x) i := by
  unfold output
  rw [eval,Int.add_mul,Int.mul_assoc,Int.add_right_comm,low_bit less]

theorem high (ac : c.natAbs≤M) (t : fits d x) (a : Carry) (p : Word)
    (wide : cut d M≤N) (j : Nat) :
    output a (c::p) N (N+j) x=output (advance a c) p N j x := by
  unfold output
  rw [eval,Int.add_mul,Int.mul_assoc,Int.add_right_comm,high_bit,
      floor_small (digit_room ac t a wide),choose_carry,Int.add_comm]

#print axioms low
#print axioms high
end SpacedBits
