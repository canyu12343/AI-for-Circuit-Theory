import RootArithmetic
import McFree

/-!
Rational shift-add values are considered up to sign and an arbitrary integral
power of two. Zero is isolated. Each positive odd integer is the unique
positive odd integer in its class.
-/

namespace Breakpoint

open RootThree

inductive RationalRun : List Rat → Prop where
  | base : RationalRun [1]
  | step {x y a b : Rat} {l : List Rat} (prev : RationalRun l)
      (hx : x∈l) (hy : y∈l) (ha : RootThree.SignedPower a)
      (hb : RootThree.SignedPower b) : RationalRun ((a*x+b*y)::l)

def DyadicEq (x y : Rat) : Prop := ∃ a : Rat, SignedPower a ∧ x = a*y

namespace Dyadic

theorem one : SignedPower 1 := ⟨0, .inl (Rat.zpow_zero 2).symm⟩

theorem neg {a : Rat} (p : SignedPower a) : SignedPower (-a) := by
  obtain ⟨i,e|e⟩ := p
  · exact ⟨i,.inr (congrArg Neg.neg e)⟩
  · exact ⟨i,.inl (by rw [e]; grind only)⟩

theorem mul {a b : Rat} (p : SignedPower a) (q : SignedPower b) :
    SignedPower (a*b) := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  refine ⟨i+j,?_⟩
  rw [Rat.zpow_add UnitThree.two.ne]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> grind only

theorem powNat (d : Nat) : SignedPower ((2:Rat)^d) :=
  ⟨(d:Int),.inl (Rat.zpow_natCast _ _).symm⟩

theorem inverse {a : Rat} (pa : SignedPower a) :
    ∃ b : Rat, SignedPower b ∧ b*a=1 := by
  obtain ⟨i,rfl|rfl⟩ := pa
  · exact ⟨2^(-i),⟨-i,.inl rfl⟩,by rw [Rat.mul_comm,pow_cancel UnitThree.two.ne]⟩
  · refine ⟨-(2^(-i)),⟨-i,.inr rfl⟩,?_⟩
    have h := pow_cancel UnitThree.two.ne i
    grind only

theorem cast_power (d : Nat) : (((2:Int)^d : Int) : Rat) = (2:Rat)^d := by
  rw [Rat.intCast_pow, Rat.intCast_ofNat]

/-- After division by the smaller shift, one unsigned shift is integral
and nonnegative. The sign remains independent of this ordering. -/
def Later (a b : Rat) : Prop :=
  ∃ d : Nat, b = a*2^d ∨ b = -(a*2^d)

theorem laterAux {i j : Int} {a b : Rat}
    (ha : a = 2^i ∨ a = -(2^i)) (hb : b = 2^j ∨ b = -(2^j))
    (hij : i ≤ j) : Later a b := by
  let d := (j-i).toNat
  have e : (2:Rat)^j = 2^i * (2:Rat)^d := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_add UnitThree.two.ne,
        show i+(d:Int)=j by unfold d; omega]
  refine ⟨d,?_⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rw [e] <;> grind only

theorem compare {a b : Rat} (ha : SignedPower a) (hb : SignedPower b) :
    Later a b ∨ Later b a := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rcases Int.le_total i j with c|c
  · exact .inl (laterAux hi hj c)
  · exact .inr (laterAux hj hi c)

theorem odd_int {u v : Int} (hu : 0<u) (hv : 0<v)
    (od : Gap.IsOdd u) (d : Nat) (p : u = 2^d*v ∨ u = -(2^d*v)) :
    u=v := by
  have pos := Int.mul_pos (Int.pow_pos (m := d) (show (0:Int)<2 by decide)) hv
  rcases p with p|p
  · cases d with
    | zero => simpa using p
    | succ j =>
      obtain ⟨k,hk⟩ := od
      rw [Int.pow_succ, Int.mul_comm ((2:Int)^j), Int.mul_assoc] at p
      omega
  · omega

theorem odd_later {u v : Int} {a b : Rat}
    (hu : 0<u) (hv : 0<v) (od : Gap.IsOdd u)
    (sa : SignedPower a) (s : Later a b)
    (e : a*(u:Rat) = b*(v:Rat)) : u=v := by
  obtain ⟨d,eq⟩ := s
  apply odd_int hu hv od d
  have nz := sa.unit.ne
  rcases eq with r|r
  · left
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, cast_power]
    rw [r] at e
    have t : a*((u:Rat)-2^d*(v:Rat))=0 := by grind only
    have := (Rat.mul_eq_zero.mp t).resolve_left nz
    grind only
  · right
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_neg, Rat.intCast_mul, cast_power]
    rw [r] at e
    have t : a*((u:Rat)+2^d*(v:Rat))=0 := by grind only
    have := (Rat.mul_eq_zero.mp t).resolve_left nz
    grind only

theorem odd_unique {u v : Int} {a b : Rat}
    (hu : 0<u) (hv : 0<v) (ou : Gap.IsOdd u) (ov : Gap.IsOdd v)
    (sa : SignedPower a) (sb : SignedPower b)
    (e : a*(u:Rat) = b*(v:Rat)) : u=v := by
  rcases compare sa sb with h|h
  · exact odd_later hu hv ou sa h e
  · exact (odd_later hv hu ov sb h e.symm).symm

end Dyadic

namespace DyadicEq

theorem refl (x : Rat) : DyadicEq x x := ⟨1,Dyadic.one,(Rat.one_mul x).symm⟩

theorem symm {x y : Rat} (h : DyadicEq x y) : DyadicEq y x := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,e⟩ := Dyadic.inverse ha
  exact ⟨b,hb,by rw [← Rat.mul_assoc,e,Rat.one_mul]⟩

theorem trans {x y z : Rat} (p : DyadicEq x y) (q : DyadicEq y z) :
    DyadicEq x z := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨a*b,Dyadic.mul ha hb,(Rat.mul_assoc a b z).symm⟩

theorem scale {a x y : Rat} (p : DyadicEq x y) (ha : SignedPower a) :
    DyadicEq (a*x) y := trans ⟨a,ha,rfl⟩ p

theorem nz {x y : Rat} (h : DyadicEq x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact prod_ne ha.unit.ne hy

theorem odd {u v : Int} (h : DyadicEq (u:Rat) (v:Rat))
    (hu : 0<u) (hv : 0<v) (ou : Gap.IsOdd u) (ov : Gap.IsOdd v) : u=v := by
  obtain ⟨b,hb,e⟩ := h
  exact Dyadic.odd_unique hu hv ou ov Dyadic.one hb (by rw [Rat.one_mul,e])

end DyadicEq

end Breakpoint
