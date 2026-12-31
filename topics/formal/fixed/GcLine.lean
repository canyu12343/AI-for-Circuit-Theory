import GcSlots

namespace Fixed.Tri
open Ratios Low
open Single (dot ss)

def value (b : Bool) (x : Nat) : Int := 2^x+(if b then 1 else -1)
def pair (q : Shift) (b : Bool) (y : Nat) : Digits :=
  [(q.sign==b,q.n),(q.sign,q.n+y)]

variable {x y k j m : Nat} {b : Bool} {V Y M l r z u : Int}

theorem pair_sum (q : Shift) (b : Bool) (y : Nat) :
    ss (pair q b y)=q.weight*value b y := by
  rcases q with ⟨a,k⟩
  cases a <;> cases b <;>
    simp [ss,dot,pair,Shift.weight,value,Int.mul_add,Int.pow_add,Int.neg_mul,Int.mul_neg] <;>
    omega

theorem Width.rep (h : Width Y y) : ∃ b, Dyadic Y (value b y) := by
  obtain ⟨v,(e|e),w⟩ := h
  · exact ⟨true,by rw [e] at w;exact w⟩
  exact ⟨false,by unfold value;simp [Int.sub_eq_add_neg] at e ⊢; rwa [←e]⟩

theorem rightTest (A : Gate Y M r) (B : Gate l r z)
    (C : r=T m j ∨ z=T m j)
    (D : EqM u l 0) (U : Dyadic Y (value b y)) (W : Dyadic M (F k)) :
    ∃ i g : Shift, ∃ n : Nat, EqM u (ss (pair i b y ++ pair g true k)) (2^n*T m j) := by
  have a := A.transfer U W (Dyadic.same r)
  have aux : ∃ q v : Shift, ∃ n : Nat, EqM u
      (q.weight*value b y+v.weight*F k) (2^n*T m j) := by
    rcases C with t|t
    · obtain ⟨i,g,n,e⟩ := a.scalePos
      exact ⟨i,g,n,.ofEq (by rwa [←t])⟩
    obtain ⟨i,g,n,e⟩ := a.scalePos
    obtain ⟨p,f,s,d⟩ := B.scalePos
    refine ⟨f.times i,f.times g,n+s,?_⟩
    rw [Shift.act,Shift.act,Int.mul_assoc,Int.mul_assoc,←Int.mul_add,e,Int.pow_add,
      ←t,Int.mul_assoc ((2:Int)^n),←d,Int.mul_add,Int.mul_left_comm f.weight]
    have zz := ((D.scale p.weight).scale (2^n)).rev
    simp only [Int.mul_zero] at zz
    simpa only [Int.zero_add] using zz.plus (.same ((2:Int)^n*(f.weight*r)))
  obtain ⟨i,g,n,e⟩ := aux
  refine ⟨i,g,n,?_⟩
  rw [sum_append,pair_sum,pair_sum]
  rwa [show value true k=F k by exact Int.add_comm _ _]
end Fixed.Tri
