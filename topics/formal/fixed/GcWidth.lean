import GcLine
import GaUsage
namespace Fixed.Tri
open Ratios Low
variable {a b x y m i j : Nat} {l r u v z : Int}

theorem F_width (p : Dyadic u (F x)) : Width u x :=
  ⟨F x,.inl (Int.add_comm _ _),p⟩

theorem from_pair (p q : Shift) (e : q.n≤p.n) :
    Width (p.weight+q.weight) (p.n-q.n) := by
  let b:=p.sign==q.sign
  let i:=p.n-q.n
  let f : Shift:=⟨p.sign,q.n⟩
  have eq : f.weight*value b i=p.weight+q.weight := by
    have hp : (2:Int)^q.n*2^i=2^p.n := by rw [←Int.pow_add,show q.n+i=p.n by unfold i;omega]
    cases c : p.sign <;> cases g : q.sign <;>
      simp [f,value,b,Shift.weight,c,g,Int.mul_add,Int.neg_mul,hp] <;> omega
  refine ⟨value b i,?_,⟨Shift.one,f,by rw [eq];simp⟩⟩
  unfold Bin value
  cases b <;> simp [i,Int.sub_eq_add_neg]

theorem one_gap (g : Gate 1 1 u) : ∃ x,Width u x := by
  obtain ⟨p,q,r,e⟩ := g
  rw [Int.mul_one,Int.mul_one] at e
  have a : Dyadic u (p.weight+q.weight) := ⟨r,Shift.one,by simp [e]⟩
  rcases Nat.le_total q.n p.n with l|l
  · obtain ⟨v,g,h⟩ := from_pair p q l
    exact ⟨_,v,g,a.thenEq h⟩
  obtain ⟨v,g,h⟩ := from_pair q p l
  rw [Int.add_comm] at h
  exact ⟨_,v,g,a.thenEq h⟩

theorem fourSum (l0 : Gate u v l) (z0 : Dyadic l z)
    (p : Width u x) (q : Width v y) :
    ∃ f g : Bool, ∃ i j : Shift,∃ n : Nat,
      Single.ss (pair i f x++pair j g y)=2^n*z := by
  obtain ⟨f,ef⟩ := p.rep
  obtain ⟨g,eg⟩ := q.rep
  obtain ⟨i,j,n,e⟩ := (l0.transfer ef eg z0).scalePos
  exact ⟨f,g,i,j,n,by rw [sum_append,pair_sum,pair_sum,e]⟩

end Fixed.Tri
