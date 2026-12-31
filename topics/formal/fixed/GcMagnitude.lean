import GcLower
import FuShifts

namespace Fixed.Tri
open Low Ratios Build Provide
variable {m i x y w a b : Nat} {u v : Int} {N : Net}

theorem unscale (h : Dyadic u v) (odd : ¬(2:Int) ∣ v) :
    ∃ n : Nat, u.natAbs=2^n*v.natAbs := by
  obtain ⟨p,q,e⟩ := h
  have z:=congrArg Int.natAbs e.symm
  simp only [Int.natAbs_mul,Shift.eval_abs] at z
  have odd' : ¬(2:Int)∣(v.natAbs:Int) := by omega
  have f:=congrArg (fun t:Nat=>(t:Int)) z
  simp only [Int.natCast_mul,Int.natCast_pow] at f
  obtain ⟨k,l⟩ := odd_scale odd' (s:=q.n) (t:=p.n) (v:=(u.natAbs:Int)) f
  exact ⟨k,Int.ofNat_inj.mp (by rw [Int.natCast_mul,Int.natCast_pow];exact l)⟩

theorem magnitude (h : Dyadic u v) (odd : ¬(2:Int) ∣ v) : v.natAbs ≤ u.natAbs := by
  obtain ⟨n,rfl'⟩:=unscale h odd
  rw [rfl']
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem minimum (h : Width u x) (large : 0<x) : 2^x≤u.natAbs+1 := by
  obtain ⟨v,e,p⟩ := h
  have d : (2:Int)∣2^x := by simpa using even_shift 1 x large
  have k : (↑((2:Nat)^x):Int)=2^x := Int.natCast_pow 2 x
  have f : ¬(2:Int)∣v := by unfold Bin at e;omega
  have z := magnitude p f
  unfold Bin at e
  omega

theorem peak (g : N.Run Gate m) (ok : N.Has m) (hi : i≤m) :
    2^(optimal m i)+1 ≤ (N.X i).natAbs := by
  obtain ⟨x,f,u,p⟩ := all_gaps g ok hi
  have pos:=start_pos m
  have := first_le m i
  by_cases e : optimal m i=x
  · have d : (2:Int)∣2^x := by simpa using even_shift 1 x (by omega)
    have t := magnitude (p e) (by unfold F;omega)
    have k : (↑((2:Nat)^x):Int)=2^x := Int.natCast_pow 2 x
    rw [e]
    unfold F at t;omega
  have t:=minimum u (by omega)
  have r := Nat.pow_le_pow_right (n:=2) (by decide) (show optimal m i+1≤x by omega)
  have a := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤optimal m i by omega)
  rw [Nat.pow_succ] at r
  omega
end Fixed.Tri
