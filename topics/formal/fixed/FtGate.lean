import FtChain
namespace Fixed.Ratios
open Four

structure Shift where
  sign : Bool
  n : Nat
deriving Repr

namespace Shift

def weight (s : Shift) : Int := if s.sign then 2^s.n else -(2^s.n)
def term (s : Shift) : Term := ⟨s.sign,s.n⟩
def times (x y : Shift) : Shift := ⟨x.sign == y.sign,x.n+y.n⟩
def neg (x : Shift) : Shift := ⟨!x.sign,x.n⟩
def one : Shift := ⟨true,0⟩

@[simp] theorem term_exp (s : Shift) : s.term.exp = s.n := rfl
@[simp] theorem value_one : one.weight = 1 := rfl
@[simp] theorem n_times (s t : Shift) : (s.times t).n = s.n+t.n := rfl
@[simp] theorem act (s t : Shift) : (s.times t).weight = s.weight*t.weight := by
  cases s with | mk a m =>
    cases t with | mk b n =>
      cases a <;> cases b <;> simp [weight,times,Int.pow_add,Int.neg_mul,Int.mul_neg]

@[simp] theorem changeSign (s : Shift) : s.neg.weight = -s.weight := by
  cases s with | mk a m => cases a <;> simp [neg,weight]

@[simp] theorem term_eval (s : Shift) : s.term.eval 0 = s.weight := by
  simp [Term.eval,term,weight]

theorem eval_abs (s : Shift) : s.weight.natAbs = 2^s.n := by
  unfold weight
  split <;> simp only [Int.natAbs_neg,Int.natAbs_pow] <;> rfl

end Shift

/-- A permissive exact gate on signed integers. -/
def Gate (x y z : Int) : Prop :=
  ∃ a b r : Shift, a.weight*x+b.weight*y = r.weight*z

def Dyadic (x y : Int) : Prop := ∃ a b : Shift, a.weight*x=b.weight*y

def Decode (B : Book) (P : Pair) (x : Int) : Prop :=
  ∃ a b r : Shift, P.left ≠ P.right ∧ P.exp = (a.n:Int)-b.n ∧
    a.weight*weight (B.words P.left) + b.weight*weight (B.words P.right) = r.weight*x

theorem Gate.decode {B : Book} {i j : Axis} {x y z : Int}
    (h : Gate x y z) (hx : Dyadic x (weight (B.words i)))
    (hy : Dyadic y (weight (B.words j))) (ij : i ≠ j) :
    ∃ e, Decode B ⟨i,j,e⟩ z := by
  obtain ⟨a,b,r,op⟩ := h
  obtain ⟨s,t,h1⟩ := hx
  obtain ⟨u,v,h2⟩ := hy
  let p := (a.times u).times t
  let q := (b.times s).times v
  refine ⟨(p.n:Int)-q.n,p,q,(r.times s).times u,ij,rfl,?_⟩
  change p.weight*weight (B.words i) + q.weight*weight (B.words j) = _
  simp only [p,q,Shift.act,Int.mul_assoc]
  rw [←h1,←h2]
  have hh := congrArg (fun l => s.weight*u.weight*l) op
  simp only [Int.mul_add] at hh
  rw [show a.weight * (u.weight * (s.weight * x)) =
        s.weight*u.weight*(a.weight*x) by ac_rfl,
      show b.weight * (s.weight * (u.weight * y)) =
        s.weight*u.weight*(b.weight*y) by ac_rfl,hh]
  ac_rfl

theorem Gate.compose {x y z d u v t : Int}
    (a : Gate x y u) (b : Gate z d v) (c : Gate u v t) :
    ∃ (i j k l r : Shift), i.weight*x+j.weight*y+(k.weight*z+l.weight*d)=r.weight*t := by
  obtain ⟨f,g,p,h⟩ := a
  obtain ⟨s,o,q,h'⟩ := b
  obtain ⟨w,z',r,h''⟩ := c
  refine ⟨(w.times q).times f,(w.times q).times g,(z'.times p).times s,
    (z'.times p).times o,(p.times q).times r,?_⟩
  simp only [Shift.act]
  rw [Int.mul_assoc _ f.weight,Int.mul_assoc _ g.weight,Int.mul_assoc _ s.weight,
    Int.mul_assoc _ o.weight,←Int.mul_add,←Int.mul_add,h,h',
    Int.mul_assoc _ r.weight,←h'',Int.mul_add]
  congr 1 <;> ac_rfl

end Fixed.Ratios
