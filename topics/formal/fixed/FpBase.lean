import FgPlan
import FuSize

set_option exponentiation.threshold 65536
namespace Fixed.Low.Emit
open Ratios Probes Build

def A := unit 0
def B := (2:Int)^100 * unit 1
def C := (2:Int)^200 * unit 2
def K : Nat := 32768
def t : Int := 2^K
def W := t*B + C

def pair (j : Axis) : Int := if j=0 then A+B else if j=1 then A+C
  else 2^32668 * unit 1 + unit 2

def side (i : Nat) : Axis := if i%2=0 then 1 else 2
def other (i : Nat) : Axis := if i%2=0 then 2 else 1
def link (i : Nat) : Axis := if i%2=0 then 0 else 1
def b (i : Nat) := if i%2=0 then B else C
def c (i : Nat) := if i%2=0 then C else B

theorem all3 {P : Axis → Prop} (a : P 0) (b : P 1) (c : P 2) :
    ∀ j, P j := by
  intro j
  have h := (by decide : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) j
  rcases h with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem as_odd {x : Int} (p : 0<x) (h : x%2=1) : Odd x := ⟨p,by omega⟩

theorem unit_odd (j : Axis) : Odd (unit j) := by
  apply as_odd
  · exact all3 (P:=fun k => 0<unit k) (by decide) (by decide) (by decide) j
  exact all3 (P:=fun k => unit k%2=1) (by decide) (by decide) (by decide) j

theorem mark_odd : Odd mark := as_odd (by decide) (by decide)

theorem pair_odd (j : Axis) : Odd (pair j) := by
  apply as_odd
  · exact all3 (P:=fun k => 0<pair k) (by decide) (by decide) (by decide) j
  exact all3 (P:=fun k => pair k%2=1) (by decide) (by decide) (by decide) j

theorem W_eq : W = 2^200 * pair 2 := by decide
theorem W_gt : mark < pair 2 := by decide

theorem b_next (i : Nat) : b (i+1) = c i := by
  unfold b c
  split <;> split <;> first | rfl | omega

theorem as_link (i : Nat) : pair (link i) = A+b i := by
  unfold link b
  split <;> rfl

theorem alt_i {P : Nat → Prop} (a : ∀ i, i%2=0 → P i)
    (b : ∀ i, i%2≠0 → P i) (i : Nat) : P i :=
  if h : i%2=0 then a i h else b i h

def amp (i : Nat) := K * level i
def inc (i : Nat) := K * Build.next i
def mulX (i : Nat) : Int := 2^amp i
def mulY (i : Nat) : Int := 2^inc i

theorem even {i : Nat} (h : i%2=0) : mulY i=t*mulX i := by
  rw [mulY,inc,adjusted_even h,Nat.mul_add,Nat.mul_one,Nat.add_comm,Int.pow_add]
  rfl

theorem odd {i : Nat} (h : i%2≠0) : mulX i=t*mulY i := by
  rw [mulX,amp,adjusted_odd h,Nat.mul_add,Nat.mul_one,Nat.add_comm,Int.pow_add]
  rfl

theorem step (i : Nat) : mulX (i+1) = mulY i*mulX i := by
  rw [mulX,amp,add_level,Nat.mul_add,Nat.add_comm,Int.pow_add]
  rfl

#print axioms W_eq
#print axioms step
end Fixed.Low.Emit
