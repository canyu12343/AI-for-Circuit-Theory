import ByLimits
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {B:Int} {f:Cell→Int}

/-- The depth-D radius on each side is D-1. -/
def capacity (D:Nat) := 2*D-1
def pieces (k D:Nat) := (k-1)/capacity D+1
def inc (w k D:Nat) := need w (pieces k D) (capacity D)
def cost (w k D:Nat) (B:Int) := ((k:Int)+1)*B+inc w k D
def pivot (a w k D:Nat) := (k:Int)*((a:Int)+k-1)-inc w k D
def curve (a w k D:Nat) (B:Int) :=
  if D=1 then priceK a k B else min (priceK a k B) (cost w k D B)

theorem dimensions (hk:1≤k) (hd:2≤D) :
    Size k D (pieces k D) (capacity D):=by
  have t:3≤capacity D:=by unfold capacity;omega
  have:=Nat.div_add_mod (k-1) (capacity D)
  have:=Nat.mod_lt (k-1) (show 0<capacity D by omega)
  refine ⟨hd,by unfold capacity;omega,Nat.succ_pos _,?_,?_⟩
  · rw [pieces,Nat.add_sub_cancel];omega
  rw [pieces,Nat.mul_add,Nat.mul_one];omega

theorem enough (h:Size k D H L) (hw:5≤w) (hb:(w:Int)≤B) (small:k≤4*D-2) :
    need w H L≤B+w-5:=by
  have l:=h.length;have m:=h.step;have p:=h.count
  have le:H≤2:=by
    by_cases g:3≤H
    · have:=Nat.mul_le_mul_left L (show 2≤H-1 by omega)
      have:=h.last;omega
    omega
  rcases (show H=1 ∨ H=2 by omega) with e|e <;> rw [e] <;> unfold need <;> omega

/-- All parameter values at depth at least two, with one genuine
    non-target coefficient and no repeated coefficients. -/
theorem one_helper (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (p:AddRight n B f) (hd:2≤D) :
    AtOne a k w D f (cost w k D B):=
  one_exact v ha hk hw hn (dimensions (by omega) hd) p

/-- Unrestricted graph length. A separate numerical budget extends
    the region beyond k ≤ 4D-2 when the per-word price is large. -/
theorem frontier (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (hd:1≤D)
    (scope:D=1 ∨ k≤4*D-2 ∨ inc w k D≤B+w-5) :
    Exact a k w D f (curve a w k D B):=by
  by_cases e:D=1
  · subst D
    rw [curve,ite_eq_left rfl]
    exact depth_one v ha hk hw hn hb p
  rw [curve,ite_eq_right e]
  have h:=dimensions (k:=k) (D:=D) (by omega) (by omega)
  apply either_cost v ha hk hw hn hb p h
  rcases scope with r|r|r
  · contradiction
  · exact enough h (by omega) hb r
  exact r

theorem in_range (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (hd:2≤D) (small:k≤4*D-2) :
    Exact a k w D f (min (priceK a k B) (cost w k D B)):=by
  have h:=frontier v ha hk hw hn hb p (D:=D) (by omega) (.inr (.inl small))
  rw [curve,ite_eq_right (by omega)] at h
  exact h

theorem turning_point (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) (hb:(w:Int)≤B) (p:AddRight n B f) (hd:2≤D)
    (scope:k≤4*D-2 ∨ inc w k D≤B+w-5) :
    (Exact a k w D f (priceK a k B) ↔ pivot a w k D≤B) ∧
    (Exact a k w D f (cost w k D B) ↔ B≤pivot a w k D):=by
  have g:=frontier v ha hk hw hn hb p (D:=D) (by omega) (.inr scope)
  rw [curve,ite_eq_right (by omega)] at g
  have unique:∀A:Int,Exact a k w D f A↔A=min (priceK a k B) (cost w k D B):=by
    intro A
    constructor
    · intro x
      obtain ⟨l,o,z,d,c⟩:=x.1
      obtain ⟨t,u,r,s,e⟩:=g.1
      have:=g.2 l o z (timed d)
      have:=x.2 t u r (timed s)
      omega
    intro eq
    rw [eq];exact g
  rw [unique,unique]
  simp only [priceK,cost,pivot,Int.add_mul,Int.mul_add,Int.mul_sub,Int.one_mul]
  omega

theorem four_target {n:Nat} (hn:14≤n) (p:AddRight n 16 f) :
    Exact 8 4 14 1 f 108 ∧ Exact 8 4 14 2 f 102 ∧
    ∀D,3≤D→Exact 8 4 14 D f 94:=by
  have v:Valid 8 4:=⟨by decide,by decide,by decide⟩
  refine ⟨depth_one v (by decide) (by decide) (by decide) hn (by decide) p,
    in_range v (by decide) (by decide) (by decide) hn (by decide) p (by decide) (by decide),?_⟩
  intro D h
  have m:=in_range v (by decide) (by decide) (by decide) hn (by decide) p
    (D:=D) (by omega) (by omega)
  have q:pieces 4 D=1:=by
    rw [pieces,Nat.div_eq_of_lt (by unfold capacity;omega)]
  unfold cost inc at m
  rw [q] at m
  have e:need 14 1 (capacity D)=14:=by simp [need]
  rw [e] at m
  exact m

#print axioms one_helper
#print axioms frontier
#print axioms turning_point
#print axioms four_target
end WordBits.Frontier
