import FtTheorem
namespace Fixed.Probes
open Ratios

/-- A gate with both incoming shifts at most k. This also contains the
    ordinary grammar, where one of the multipliers has exponent zero. -/
def Within (k : Nat) (x y z : Int) :=
  ∃ a b r : Shift, a.n ≤ k ∧ b.n ≤ k ∧ a.weight*x + b.weight*y = r.weight*z

variable {m k w : Nat}
theorem Within.bounded {x y z : Int} (run : Within k x y z)
    (h : x.natAbs < 2^w) (g : y.natAbs < 2^w) :
    z.natAbs < 2^(w+(k+1)) := by
  obtain ⟨a,b,r,ha,hb,e⟩ := run
  have upper (u : Shift) (t : Int) (small : u.n ≤ k) (val : t.natAbs < 2^w) :
      (u.weight*t).natAbs < 2^(w+k) := by
    rw [Int.natAbs_mul,u.eval_abs,Nat.pow_add,Nat.mul_comm (2^w)]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left val (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small))
  have s := Int.natAbs_add_le (a.weight*x) (b.weight*y)
  rw [e,Int.natAbs_mul,r.eval_abs] at s
  have p := upper a x ha h
  have q := upper b y hb g
  have r' : z.natAbs ≤ 2^r.n*z.natAbs :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  rw [←Nat.add_assoc,Nat.pow_succ]
  omega

def Tree.limited (k : Nat) : Tree → Prop
  | one => True
  | fork z a b => a.limited k ∧ b.limited k ∧ Within k a.value b.value z

theorem Tree.pos (t : Tree) : 1 ≤ t.leaves := by
  induction t with
  | one => exact Nat.le_refl _
  | fork _ a b i j => simp only [leaves];omega

theorem Tree.ceiling {t : Tree} (h : t.limited k) {d : Nat} (s : t.leaves ≤ d+1) :
    t.value.natAbs < 2^(1+d*(k+1)) := by
  induction t generalizing d with
  | one =>
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_right 1 (d*(k+1)))
    exact Nat.lt_of_lt_of_le (show (1:Int).natAbs < 2^1 by decide) h
  | fork z a b i j =>
    obtain ⟨p,q,r⟩ := h
    have hp := a.pos
    have hq := b.pos
    rw [leaves] at s
    cases d with
    | zero => omega
    | succ n =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact r.bounded (i p (d:=n) (by omega)) (j q (d:=n) (by omega))

/-- Only the three small trees and the last X gate need this limit. -/
def Net.LocalLimit (N : Net m) (k : Nat) :=
  (N.trees 0).limited k ∧ (N.trees 1).limited k ∧ (N.trees 2).limited k ∧
  Within k (N.atTree 0) (N.nextSide (m-1)) (N.X m)

theorem Net.largeShift {N : Net m} (ok : N.Realizes) (hm : 2 ≤ m)
    (cap : N.LocalLimit k) :
    2^m ≤ 3*(max (3*(k+1)+1) 12800000002+12800000002)+4 := by
  obtain ⟨h0,h1,h2,g⟩ := cap
  have u := Tree.ceiling h0 (d:=2) (Nat.le_of_eq (ok.count 0))
  have v := Tree.ceiling h1 (d:=2) (Nat.le_of_eq (ok.count 1))
  have w := Tree.ceiling h2 (d:=2) (Nat.le_of_eq (ok.count 2))
  have j := g.bounded u (by unfold nextSide;split; exact w;exact v)
  rw [show 3*(k+1)+1=1+2*(k+1)+(k+1) by omega]
  exact forced ok hm j

end Fixed.Probes
