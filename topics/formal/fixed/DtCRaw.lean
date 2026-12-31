import DtCLabel

namespace Fixed.Two.Cut
open Build Ratios

/-- Signed gap x-y, with a monomial or zero allowed at x=y. -/
structure Raw where
  x : Nat
  y : Nat
  s : Int
  sign : Pol s

namespace Raw

def val (r : Raw) := (2:Int)^r.x+r.s*2^r.y

def gap (a b : Raw) := delta (a.x+b.y) (b.x+a.y)

def name (a b : Raw) := label (gap a b) (a.s*b.s)

theorem normalize (a : Raw) :
    ∃ p : Tip, p.n≤max 1 (delta a.x a.y) ∧ (a.val=0 ∨ Dyadic a.val p.val) := by
  rcases Nat.lt_trichotomy a.x a.y with lt|eq|gt
  · let p : Tip := ⟨delta a.x a.y,by unfold delta;omega,a.s,a.sign⟩
    obtain ⟨k,e⟩ := a.sign.shift
    refine ⟨p,Nat.le_max_right _ _,.inr ⟨k,⟨true,a.x⟩,?_⟩⟩
    rw [e]
    change a.s*(2^a.x+a.s*2^a.y)=2^a.x*(2^delta a.x a.y+a.s)
    rw [Int.mul_add,Int.mul_add,←Int.mul_assoc,a.sign.sq,Int.one_mul,←Int.pow_add,
      show a.x+delta a.x a.y=a.y by unfold delta;omega,Int.mul_comm a.s,Int.add_comm]
  · refine ⟨Tip.one,Nat.le_max_left _ _,?_⟩
    rcases a.sign with s|s
    · right
      refine ⟨Shift.one,⟨true,a.x+1⟩,?_⟩
      rw [Tip.unit,Shift.value_one,Int.one_mul,Int.mul_one]
      change a.val=2^(a.x+1)
      rw [val,s,Int.one_mul,Int.pow_succ,eq]
      omega
    left
    rw [val,s,Int.neg_mul,Int.one_mul,eq]
    omega
  let p : Tip := ⟨delta a.x a.y,by unfold delta;omega,a.s,a.sign⟩
  refine ⟨p,Nat.le_max_right _ _,.inr ⟨Shift.one,⟨true,a.y⟩,?_⟩⟩
  rw [Shift.value_one,Int.one_mul]
  change a.val=2^a.y*(2^delta a.x a.y+a.s)
  rw [val,Int.mul_add,←Int.pow_add,show a.y+delta a.x a.y=a.x by unfold delta;omega,
    Int.mul_comm a.s]

private theorem ordered (a b : Raw) (lt : b.x+a.y≤a.x+b.y) : Gate a.val b.val (name a b) := by
  obtain ⟨k,e⟩ := b.sign.shift
  refine ⟨⟨false,b.y⟩,⟨true,a.y+gap a b⟩,k.times ⟨true,a.y+b.y⟩,?_⟩
  rw [Shift.act,e]
  change -(2^b.y)*a.val+2^(a.y+gap a b)*b.val=b.s*2^(a.y+b.y)*(2^gap a b-a.s*b.s)
  have e1 : (2:Int)^(a.y+gap a b)*2^b.x=2^b.y*2^a.x := by
    rw [←Int.pow_add,←Int.pow_add,show a.y+gap a b+b.x=b.y+a.x by unfold gap delta;omega]
  have e2 : (2:Int)^(a.y+gap a b)*(b.s*2^b.y)=b.s*2^(a.y+b.y)*2^gap a b := by
    rw [Int.pow_add,Int.pow_add]
    ac_rfl
  have e3 : b.s*2^(a.y+b.y)*(a.s*b.s)=2^b.y*(a.s*2^a.y) := by
    rw [Int.pow_add,show b.s*(2^a.y*2^b.y)*(a.s*b.s)=(b.s*b.s)*(2^b.y*(a.s*2^a.y))
      by ac_rfl,b.sign.sq,Int.one_mul]
  rw [val,val,Int.neg_mul,Int.mul_add,Int.mul_add,e1,e2,Int.mul_sub,e3]
  omega

theorem gate (a b : Raw) : Gate a.val b.val (name a b) := by
  rcases Nat.le_total (b.x+a.y) (a.x+b.y) with h|h
  · exact ordered a b h
  have e : name a b=name b a := by unfold name gap;rw [delta_symm,Int.mul_comm]
  rw [e]
  exact (ordered b a h).swap

#print axioms gate
#print axioms normalize
end Raw
end Fixed.Two.Cut
