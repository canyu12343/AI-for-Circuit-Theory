import GtTrade

namespace Fixed.Tri.Sweep
open Build Ratios
variable {m x w l r : Nat} {z f : Int}

/-- A positive odd integer is the least absolute integer in its
    signed dyadic class. -/
theorem odd_min (h : Dyadic z f) (of' : Odd f) : f≤(z.natAbs:Int) := by
  obtain ⟨a,b,h⟩ := h
  have q := congrArg Int.natAbs h
  rw [Int.natAbs_mul,Int.natAbs_mul,a.eval_abs,b.eval_abs] at q
  have e := congrArg (fun u : Nat => (u:Int)) q
  simp only [Int.natCast_mul,Int.natCast_pow,
    Int.natAbs_of_nonneg (Int.le_of_lt of'.pos)] at e
  obtain ⟨k,g⟩ := odd_scale of'.odd (s:=b.n) (t:=a.n) (v:=z.natAbs) e.symm
  have p : 0<(z.natAbs:Int) := by rw [g];exact Int.mul_pos (Int.pow_pos (by decide)) of'.pos
  exact Int.le_of_dvd p ⟨_,g.trans (Int.mul_comm _ _)⟩

theorem gap_min (q : Width z x) (h : 0<x) : 2^x-1≤(z.natAbs:Int) := by
  obtain ⟨f,b,c⟩ := q
  rcases b with p|p
  · have u : f=F x := p.trans (Int.add_comm _ _)
    rw [u] at c
    have g := odd_min c (Provide.first h).out
    unfold F at g
    omega
  rw [p] at c
  exact odd_min c (Provide.minus h).real.out

theorem width_le (q : Width z x) (h : 0<x) (s : z.natAbs<2^w) : x≤w := by
  have p := gap_min q h
  have t : (↑((2:Nat)^x):Int) = 2^x := Int.natCast_pow 2 _
  have e : (2:Nat)^x≤2^w := by omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e

theorem width_lt (q : Dyadic z (F x)) (h : 0<x) (s : z.natAbs<2^w) : x<w := by
  have p := odd_min q (Provide.first h).out
  unfold F at p
  have t : (↑((2:Nat)^x):Int) = 2^x := Int.natCast_pow 2 _
  have e : (2:Nat)^x<2^w := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e

theorem cost_le (q : Width z x) (h : 3≤x) (s : Syntax l r 1 1 z) : x≤l := by
  have p := gap_min q (by omega)
  obtain ⟨a,b,k,_,s⟩ := s
  have g : (2:Int)^b*z≤2^a+1 ∧ -(2^a+1)≤(2:Int)^b*z := by
    have ap : 0<(2:Int)^a := Int.pow_pos (by decide)
    unfold EqAt at s
    rw [Int.mul_one] at s
    omega
  have j : ((2:Int)^b*z).natAbs=2^b*z.natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    rfl
  have f := Nat.le_mul_of_pos_left z.natAbs (Nat.two_pow_pos b)
  have t (v : Nat) : (↑((2:Nat)^v):Int)=2^v := Int.natCast_pow 2 _
  have a0 := t a
  have x0 := t x
  by_cases e : a<x
  · have u := Nat.pow_le_pow_right (n:=2) (by decide) e
    rw [Nat.pow_succ] at u
    have h8 : 8≤(2:Nat)^x := Nat.pow_le_pow_right (n:=2) (by decide) h
    omega
  omega

#print axioms width_lt
#print axioms cost_le
end Fixed.Tri.Sweep
