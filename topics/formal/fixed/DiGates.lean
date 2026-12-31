import DiInactive
import FuShifts
import FgSlice

namespace Fixed.Quad
open Ratios Build

variable {x y z : Int} {u v d p r : Nat}

/-- A front value is a signed dyadic multiple of a two-term
    expression of gap u. Zero is possible at gap zero. -/
def Source (u : Nat) (x : Int) : Prop :=
  ∃ w : Int, Local.Binom u w ∧ Dyadic x w

theorem source_eq (h : EqAt u r 1 1 x) : Source u x := by
  unfold EqAt at h
  rw [Int.mul_one] at h
  have dy : ∀ a, a=2^r*x → Dyadic x a := by
    intro a e
    exact ⟨⟨true,r⟩,Shift.one,by rw [Shift.value_one,Int.one_mul,e];rfl⟩
  rcases h with f|f|f
  · exact ⟨_,⟨2^u,1,.inl rfl,.inl rfl,rfl⟩,dy _ f⟩
  · exact ⟨_,⟨2^u,-1,.inl rfl,.inr rfl,by omega⟩,dy _ f⟩
  exact ⟨_,⟨-(2^u),1,.inr rfl,.inl rfl,by omega⟩,dy _ f⟩

theorem gate_eq (h : EqAt p r x y z ∨ EqAt p r y x z) : Gate x y z := by
  rcases h with f|f
  · exact LeftGate.gate ⟨p,r,f⟩
  exact (LeftGate.gate ⟨p,r,f⟩).swap

theorem Local.Binom.neg (h : Local.Binom u x) : Local.Binom u (-x) := by
  obtain ⟨a,b,g,f,rfl⟩ := h
  refine ⟨-a,-b,?_,?_,by omega⟩
  · unfold Local.Power at g ⊢
    omega
  · unfold Local.Pole at f ⊢
    omega

theorem Local.Binom.put (h : Local.Binom u x) (a : Shift) :
    Local.Placed a.n u (a.weight*x) := by
  unfold Shift.weight
  split
  · exact ⟨x,h,rfl⟩
  · exact ⟨-x,h.neg,by rw [Int.neg_mul,Int.mul_neg]⟩

theorem clear_gate (l : Source u x) (g : Source v y) (op : Gate x y z) :
    ∃ (a b k : Nat) (s t : Int),
      Local.Placed a u s ∧ Local.Placed b v t ∧ s+t=2^k*z := by
  obtain ⟨X,hX,wX⟩ := l
  obtain ⟨Y,hY,wY⟩ := g
  obtain ⟨i,j,k,e⟩ := (op.transfer wX wY (Dyadic.same _)).scalePos
  exact ⟨i.n,j.n,k,_,_,hX.put i,hY.put j,e⟩

/-- Pairwise active gaps give the exact line equation except
    when both gaps are within two of the binary target gap.
    An inactive neighbor also allows only an error of two. -/
structure EdgeResult (u v d : Nat) : Prop where
  both : 2<u → 2<v → Straight u v d ∨
    (WithinGap u d 2 ∧ WithinGap v d 2 ∧ WithinGap u v 2)
  left : 2<u → v≤2 → WithinGap u d 2
  right : u≤2 → 2<v → WithinGap v d 2

theorem binary_edge (hd : 2<d) (l : Source u x) (g : Source v y)
    (op : Gate x y (2^d-1)) : EdgeResult u v d := by
  obtain ⟨a,b,k,s,t,h,f,e⟩ := clear_gate l g op
  have z : Local.Placed k d (2^k * (-(2^d)+1)) :=
    ⟨_,⟨-(2^d),1,.inr rfl,.inl rfl,rfl⟩,rfl⟩
  have zero : s+t+2^k*(-(2^d)+1)=0 := by
    rw [Int.mul_sub,Int.mul_one] at e
    rw [Int.mul_add,Int.mul_neg,Int.mul_one]
    omega
  constructor
  · intro hu hv
    have m := Local.active hu hv hd h f z zero
    unfold Local.ActiveCase at m
    unfold Straight WithinGap at m ⊢
    omega
  · intro hu hv
    exact Local.inactive hv hu hd f h z (by omega)
  · intro hu hv
    exact Local.inactive hu hv hd h f z zero

/-- A selected first-layer hit of a nonambiguous binary label. -/
theorem direct (hd : 2<d) (h : EqAt u r 1 1 (2^d-1)) : u=d := by
  have one := one_zero Odd.one h
  unfold EqAt at h
  rw [Int.mul_one] at h
  have q : (8:Int)≤2^d := Local.mono (i:=3) hd
  have t : (0:Int)<2^u := Local.pos _
  rcases one with a|a
  · rw [a,Int.pow_zero] at h
    have R := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤2^r from Local.pos r)
      (show (0:Int)≤2^d-1 by omega)
    rw [Int.one_mul] at R
    omega
  rw [a,Int.pow_zero,Int.one_mul] at h
  have s : Local.Power d ((2:Int)^d) := .inl rfl
  have w : Local.Power u (-((2:Int)^u)) := .inr rfl
  exact (s.near_exact w hd (by omega) (by omega)).symm

theorem first_size (hu : 2<u) (h : EqAt u r 1 1 x) :
    r=0 ∧ 2^u≤x.natAbs+1 := by
  have hr := (one_zero Odd.one h).resolve_left (by omega)
  unfold EqAt at h
  rw [Int.mul_one,hr,Int.pow_zero,Int.one_mul] at h
  have eq : (↑((2:Nat)^u):Int) = 2^u := Int.natCast_pow 2 u
  omega

end Fixed.Quad
