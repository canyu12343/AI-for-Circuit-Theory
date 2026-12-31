import GcRigid
namespace Fixed.Tri
open Low Ratios
variable {u v : Int} {a y x n k b j r d : Nat}

/-- Four arithmetic alternatives. The final inequality also
    covers all higher wraps around the exponent cycle. -/
def Mode (x y d : Nat) := y=d ∨ y+d=x ∨ y=x+d ∨ y+d=2*x ∨ 2*x+d≤y

theorem mode_of_mod (large : 2*d<x)
    (e : (a+y)%x=a%x+d ∨ (a+y)%x+d=a%x) : Mode x y d := by
  unfold Mode
  by_cases big : 2*x+d≤y
  · omega
  have f : a%x<x := Nat.mod_lt _ (by omega)
  by_cases t : y<x
  · rcases wrap (a:=a) (b:=y) (by omega : 0<x) t with q|q <;> omega
  by_cases q : y<2*x
  · rw [show a+y=a+(y-x)+x by omega,Nat.add_mod_right] at e
    rcases wrap (a:=a) (b:=y-x) (by omega : 0<x) (by omega) with q|q <;> omega
  rw [show a+y=a+(y-2*x)+x+x by omega,Nat.add_mod_right,Nat.add_mod_right] at e
  rcases wrap (a:=a) (b:=y-2*x) (by omega : 0<x) (by omega) with q|q <;> omega

theorem signAt (b : Bin x u) (e : y+d=2*x) (hi : 2*d<x)
    (low : a%x+5≤x) (q : (a+y)%x=a%x+d ∨ (a+y)%x+d=a%x)
    (s : EqM u v (2^(a%x))) (t : EqM u (-(2^y*v)) (2^((a+y)%x))) : False := by
  have z : (a+y)%x+d=a%x := by
    have rel : (a+y+d)%x=a%x := by
      rw [Nat.add_assoc,e,Nat.two_mul,←Nat.add_assoc,Nat.add_mod_right,Nat.add_mod_right]
    rcases wrap (a:=a+y) (b:=d) (by omega : 0<x) (by omega) with f|f <;> omega
  have opp := t.scale (2^d)
  rw [Int.mul_neg,←Int.mul_assoc,←Int.pow_add,Nat.add_comm d y,e,←Int.pow_add,
    Nat.add_comm d,z] at opp
  have w := (b.double.right v).chain ((show EqM u (1*v) v from .ofEq (by simp)).chain s)
  have same := opp.rev.chain w.neg
  have p := b.noWrap (by omega)
  have z1 : (2:Int)^(a%x)≤2^(x-5) := by
    have r := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide)
      (show a%x ≤ x-5 by omega))
    rw [Int.natCast_pow,Int.natCast_pow] at r
    exact r
  have z2 := Int.pow_pos (m:=a%x) (by decide : (0:Int)<2)
  have := same.small (by omega) (by omega)
  omega
end Fixed.Tri
