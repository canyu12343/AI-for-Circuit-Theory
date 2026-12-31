import DtSelect
import FuRep

namespace Fixed.Two
open Build Ratios

/-- All three numbers are positive odd. The output magnitude is bounded
    by 2^d+1, and each of the two physical shifts by d. -/
structure Safe (d : Nat) (x y z : Int) : Prop where
  real : RealGate x y z
  mag : z≤2^d+1
  shifts : Limited d x y z

variable {d w p r : Nat} {x y z : Int}

theorem Safe.mono {k : Nat} (h : Safe d x y z) (le : d≤k) : Safe k x y z := by
  obtain ⟨i,j,a,b,c⟩ := h.shifts
  have := monotone le
  have := h.mag
  exact ⟨h.real,by omega,i,j,by omega,by omega,c⟩

theorem Tip.safe (a : Tip) (u : a.n≤d) : Safe d 1 1 a.val := by
  have := monotone u
  have := a.sign
  exact ⟨a.real,by unfold Tip.val;omega,a.n,0,u,Nat.zero_le _,.inl a.at⟩

theorem Tip.cap (a : Tip) (u : a.n≤d) : a.val≤2^d+1 := (a.safe u).mag

private theorem fixed_le (px : Odd x) (py : Odd y) (hx : x≤2^d+1) (hy : y≤2^d+1)
    (hz : Ask w z) (wd : w+2≤d) (g : EqAt p r x y z) : p≤d ∧ r≤d := by
  have q := pos d
  have x0 := px.pos
  have y0 := py.pos
  have z0 := hz.big
  rcases one_zero py g with h|h
  · subst p
    refine ⟨Nat.zero_le _,?_⟩
    by_cases b : d<r
    · have m := twice b
      have t := Int.mul_le_mul_of_nonneg_left (show 2≤z by omega)
        (Int.le_of_lt (pos r))
      unfold EqAt at g
      rw [Int.pow_zero,Int.one_mul] at g
      have := four wd
      have := pos w
      omega
    omega
  subst r
  refine ⟨?_,Nat.zero_le _⟩
  by_cases b : d<p
  · have m := twice b
    have t := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega)
      (Int.le_of_lt (pos p))
    rw [Int.mul_one] at t
    unfold EqAt at g
    rw [Int.pow_zero,Int.one_mul] at g
    have := hz.fit
    have := four wd
    have := pos w
    omega
  omega

theorem safe_hit (px : Odd x) (py : Odd y) (hx : x≤2^d+1) (hy : y≤2^d+1)
    (hz : Ask w z) (wd : w+2≤d) (g : Gate x y z) : Safe d x y z := by
  have a := RealGate.of_gate px py hz.odd g
  have := hz.fit
  have := monotone (show w≤d by omega)
  refine ⟨a,by omega,?_⟩
  rcases a.rule with ⟨i,j,e⟩|⟨i,j,e⟩
  · have b := fixed_le px py hx hy hz wd (p:=i) (r:=j) e
    exact ⟨i,j,b.1,b.2,.inl e⟩
  have b := fixed_le py px hy hx hz wd (p:=i) (r:=j) e
  exact ⟨i,j,b.1,b.2,.inr e⟩

private theorem subtract (_px : Odd x) (py : Odd y) (hx : x≤2^d+1) (lt : y<x) :
    ∃ r z, r≤d ∧ Odd z ∧ z≤2^d ∧ x-y=2^r*z := by
  obtain ⟨k,u,o,e⟩ := factor_pos (x-y) (by omega)
  have b := py.pos
  have t := Int.le_of_dvd (show 0<x-y by omega) (show u∣x-y from ⟨2^k,e.trans (Int.mul_comm _ _)⟩)
  have m := Int.le_of_dvd (show 0<x-y by omega) (show 2^k∣x-y from ⟨u,e⟩)
  have le : k≤d := by
    by_cases z : d<k
    · have := twice z
      have := pos d
      omega
    omega
  exact ⟨k,u,le,o,by omega,e⟩

/-- Spare terminals use a difference, except on the diagonal. This
    avoids even the possible extra bit in the exact right shift. -/
theorem spare (px : Odd x) (py : Odd y) (hx : x≤2^d+1) (hy : y≤2^d+1) (d0 : 1≤d) :
    ∃ z, Safe d x y z := by
  rcases Int.lt_trichotomy x y with l|l|l
  · obtain ⟨k,u,hk,o,b,e⟩ := subtract py px hy l
    have h : EqAt 0 k x y u := .inr (.inr (by simpa using e))
    exact ⟨u,⟨px,py,o,.inl ⟨0,k,h⟩⟩,by omega,0,k,Nat.zero_le _,hk,.inl h⟩
  · subst y
    have h : EqAt 0 1 x x x := .inl (by rw [Int.pow_zero,Int.one_mul,Int.pow_one];omega)
    exact ⟨x,⟨px,px,px,.inl ⟨0,1,h⟩⟩,hx,0,1,Nat.zero_le _,d0,.inl h⟩
  obtain ⟨k,u,hk,o,b,e⟩ := subtract px py hx l
  have h : EqAt 0 k x y u := .inr (.inl (by simpa using e))
  exact ⟨u,⟨px,py,o,.inl ⟨0,k,h⟩⟩,by omega,0,k,Nat.zero_le _,hk,.inl h⟩

#print axioms safe_hit
#print axioms spare
end Fixed.Two
