import FgPlan
import SkDigits

namespace Fixed.Ratios
variable {x y z a b c : Int}

@[simp] theorem Dyadic.same (x : Int) : Dyadic x x :=
  ⟨Shift.one,Shift.one,rfl⟩

theorem Dyadic.rev (g : Dyadic x y) : Dyadic y x := by
  obtain ⟨s,t,q⟩ := g
  exact ⟨t,s,q.symm⟩

theorem Dyadic.thenEq (g : Dyadic x y) (h : Dyadic y z) : Dyadic x z := by
  obtain ⟨p,q,e⟩ := g
  obtain ⟨u,v,f⟩ := h
  exact ⟨u.times p,q.times v,by
    rw [Shift.act,Shift.act,Int.mul_assoc,e,Int.mul_left_comm u.weight,f,Int.mul_assoc]⟩

theorem Dyadic.byRight (s : Shift) : Dyadic x (s.weight*x) :=
  ⟨s,Shift.one,by simp⟩

theorem Gate.swap (g : Gate x y z) : Gate y x z := by
  obtain ⟨p,q,r,e⟩ := g
  exact ⟨q,p,r,by rw [Int.add_comm,e]⟩

theorem Gate.rescaleLeft (g : Gate x y z) (h : Dyadic x a) : Gate a y z := by
  obtain ⟨p,q,r,e⟩ := g
  obtain ⟨u,v,f⟩ := h
  refine ⟨p.times v,u.times q,u.times r,?_⟩
  rw [Shift.act,Shift.act,Shift.act,Int.mul_assoc,←f,Int.mul_left_comm p.weight,
    Int.mul_assoc,←Int.mul_add,e,Int.mul_assoc]

theorem Gate.rescaleOut (g : Gate x y z) (h : Dyadic z c) : Gate x y c := by
  obtain ⟨p,q,r,e⟩ := g
  obtain ⟨u,v,f⟩ := h
  refine ⟨u.times p,u.times q,r.times v,?_⟩
  rw [Shift.act,Shift.act,Shift.act,Int.mul_assoc,Int.mul_assoc,←Int.mul_add,
    e,Int.mul_left_comm u.weight,f,Int.mul_assoc]

theorem Gate.transfer (g : Gate x y z) (u : Dyadic x a) (v : Dyadic y b) (w : Dyadic z c) :
    Gate a b c :=
  (((g.rescaleLeft u).swap.rescaleLeft v).swap).rescaleOut w

theorem Gate.scalePos (g : Gate x y z) :
    ∃ (a b : Shift) (k : Nat), a.weight*x+b.weight*y=2^k*z := by
  obtain ⟨a,b,r,h⟩ := g
  by_cases p : r.sign=true
  · exact ⟨a,b,r.n,by rw [h]; simp [Shift.weight,p]⟩
  refine ⟨a.neg,b.neg,r.n,?_⟩
  rw [Shift.changeSign,Shift.changeSign,Int.neg_mul,Int.neg_mul,←Int.neg_add,h]
  simp [Shift.weight,p,Int.neg_mul]
end Fixed.Ratios

namespace Fixed.Low
open Ratios
open Single (ss)
abbrev Dig := Bool × Nat
abbrev Digits := List Dig
def Few (x : Int) (n : Nat) : Prop :=
  ∃ w : Digits, w.length=n ∧ Dyadic x (ss w)

def shiftBy (a : Shift) (w : Digits) : Digits :=
  w.map fun t => (a.sign == t.1,a.n+t.2)

theorem sum_shift (a : Shift) (w : Digits) :
    ss (shiftBy a w)=a.weight*ss w := by
  induction w with
  | nil => simp [shiftBy,ss]
  | cons t w ih =>
    obtain ⟨b,i⟩ := t
    change ss ((a.sign==b,a.n+i)::shiftBy a w)=_
    rw [Single.Digits.ss_cons,ih,Single.Digits.ss_cons,Int.mul_add]
    unfold Shift.weight Single.dot
    cases b <;> by_cases h : a.sign=true <;>
      simp [h,Int.pow_add,Int.neg_mul,Int.mul_neg]

theorem sum_append (u v : Digits) :
    ss (u++v)=ss u+ss v := by simp [ss,List.map_append]

theorem Few.one : Few 1 1 := ⟨[(true,0)],rfl,Dyadic.same _⟩

theorem Few.join {x y z : Int} {a b : Nat} (g : Gate x y z) (p : Few x a) (q : Few y b) :
    Few z (a+b) := by
  obtain ⟨l,rfl,h⟩ := p
  obtain ⟨r,rfl,u⟩ := q
  obtain ⟨i,j,k,v⟩ := g.transfer h u (Dyadic.same z)
  refine ⟨shiftBy i l ++ shiftBy j r, by simp [shiftBy],?_⟩
  rw [sum_append,sum_shift,sum_shift,v]
  exact Dyadic.byRight k

end Fixed.Low
