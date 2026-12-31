import GpDigits

namespace Fixed.Tri.Sweep
open Ratios Build

variable {a b c : Shift} {x y h n i j m k p w : Nat} {z : Int}

private theorem signed (a : Shift) (i : Nat) :
    a.weight*F i = 2^a.n+2^(a.n+i) ∨ a.weight*F i = -(2^a.n+2^(a.n+i)) := by
  unfold F Shift.weight
  split
  · left
    rw [Int.mul_add,Int.mul_one,Int.pow_add]
  right
  rw [Int.neg_mul,Int.mul_add,Int.mul_one,Int.pow_add]

private theorem gap4 (h : p+4≤k) : 16*(2:Int)^p ≤ 2^k := by
  have u := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [Int.natCast_pow,Int.natCast_pow,Int.pow_add,Int.mul_comm] at u
  exact u

private theorem gap1 (h : p+1≤k) : 2*(2:Int)^p ≤ 2^k := by
  have u := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [Int.natCast_pow,Int.natCast_pow,Int.pow_add,Int.mul_comm] at u
  exact u

private theorem prod_le (s : Shift) (h : Fits w z) :
    -(2:Int)^(s.n+w) < s.weight*z ∧ s.weight*z < 2^(s.n+w) := by
  have l : (s.weight*z).natAbs < 2^(s.n+w) := by
    rw [Int.natAbs_mul,s.eval_abs,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)
  have p : (↑((2:Nat)^(s.n+w)):Int) = 2^(s.n+w) := Int.natCast_pow 2 _
  omega

private theorem less (a : Shift) (hi : 4≤i) (h : a.n+i+4≤k) :
    -2^k<8*(a.weight*F i) ∧ 8*(a.weight*F i)<2^k := by
  have x := gap4 h
  have y := gap4 (p:=a.n) (k:=a.n+i) hi'
  have z : 0<(2:Int)^a.n := Int.pow_pos (by decide)
  have p := signed a i
  omega
where hi' : a.n+4≤a.n+i := by omega

private theorem greater (a : Shift) :
    let k := a.n+i
    a.weight*F i≥2^k ∨ a.weight*F i≤ -2^k := by
  have p := signed a i
  have h : 0<(2:Int)^a.n := Int.pow_pos (by decide)
  dsimp only
  omega

private theorem clash {A B C D t : Int} (e : A+(B+C)=D)
    (p : -t<2*A ∧ 2*A<t) (q : -t<16*D ∧ 16*D<t)
    (b : B≥t ∨ B≤ -t) (c : -t<8*C ∧ 8*C<t) : False := by
  omega

/-- The larger high endpoint wins against the other pair, the target
    and a left operand of fewer than 2x bits. -/
theorem high {x : Nat} (hi : i<2*m) (wide : 3*B m < x)
    (eq : c.weight*z+(a.weight*F y+b.weight*F h)=2^n*T m i)
    (pos : c.n≤n) (gap : n+2*x≤a.n+y)
    (far : a.n+y+4≤b.n+h ∨ b.n+h+4≤a.n+y)
    (py : 4≤y) (ph : 4≤h)
    (sm : z.natAbs<2^(2*x-1)) : False := by
  have base : 40<B m := by unfold B Q;omega
  have bounds (k : Nat) (g : n+2*x≤k) :
      (-2^k<2*(c.weight*z) ∧ 2*(c.weight*z)<2^k) ∧
      (-2^k<16*(2^n*T m i) ∧ 16*(2^n*T m i)<2^k) := by
    have p := prod_le c (show Fits (2*x-1) z from sm)
    have q : -(2:Int)^(n+(B m+4)) < 2^n*T m i ∧ 2^n*T m i < 2^(n+(B m+4)) :=
      prod_le ⟨true,n⟩ (T_fit hi)
    have a1 := gap1 (p:=c.n+(2*x-1)) (k:=k) (by omega)
    have a2 := gap4 (p:=n+(B m+4)) (k:=k) (by omega)
    omega
  rcases far with l|l
  · obtain ⟨p,q⟩ := bounds (b.n+h) (by omega)
    rw [Int.add_comm (a.weight*F y)] at eq
    exact clash eq p q (greater (i:=h) b) (less a py l)
  obtain ⟨p,q⟩ := bounds (a.n+y) gap
  exact clash eq p q (greater (i:=y) a) (less b ph l)

#print axioms high
end Fixed.Tri.Sweep
