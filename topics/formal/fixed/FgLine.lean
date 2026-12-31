import FgAssign
import FgNear

namespace Fixed.Low
open Ratios
open Probes (Block)
variable {x y z d e : Int} {i j : Axis} {n : Nat} {t : Block}

def Sum (x y z : Int) (n : Nat) : Prop :=
  ∃ a b c h r : Shift,
    a.weight*x+b.weight*y+(c.weight*z+h.weight*mark)=r.weight*ask n

def Line (x y z : Int) : Prop :=
  ∃ n : Nat, ∀ x' y' z', Dyadic x x' → Dyadic y y' → Dyadic z z' → Sum x' y' z' n

theorem Test.line (h : Test Gate t x y z d) (tag : Dyadic d mark)
    (u : ∃ n, t.last=ask n) : Line x y z := by
  obtain ⟨n,eq⟩ := u
  refine ⟨n,?_⟩
  intro x' y' z' a b c
  have p := h.1.transfer a b (Dyadic.same _)
  have q := h.2.1.transfer c tag (Dyadic.same _)
  have r := h.2.2
  rw [eq] at r
  exact Gate.compose p q r

theorem Line.cycle (h : Line x y z) : Line z x y := by
  obtain ⟨n,g⟩ := h
  refine ⟨n,?_⟩
  intro c a b v p q
  obtain ⟨i,j,k,r,u,e⟩ := g a b c p q v
  exact ⟨k,i,j,r,u,by rw [←e];ac_rfl⟩

theorem Line.flip (h : Line x y z) : Line x z y := by
  obtain ⟨n,g⟩ := h
  refine ⟨n,?_⟩
  intro a c b p v q
  obtain ⟨i,j,k,r,u,e⟩ := g a b c p q v
  exact ⟨i,k,j,r,u,by rw [←e];ac_rfl⟩

def duo (i j : Axis) (p q : Shift) : Int := p.weight*unit i+q.weight*unit j

theorem Direction.read (h : Direction i j x e) :
    ∃ p q : Shift, (p.n:Int)-q.n=e ∧ Dyadic x (duo i j p q) := by
  obtain ⟨p,q,r,e,g⟩ := h
  exact ⟨p,q,e,r,Shift.one,by rw [Shift.value_one,Int.one_mul];exact g.symm⟩

def atoms (i j k : Axis) (p q u v s t a b c h r : Shift) (n : Nat) : List Chunk :=
  [⟨some i,a.times p⟩,⟨some j,a.times q⟩,
   ⟨some i,b.times u⟩,⟨some k,b.times v⟩,
   ⟨some j,c.times s⟩,⟨some k,c.times t⟩,⟨none,h⟩,⟨none,r.neg⟩,
   ⟨some 0,r.neg.times ⟨true,40000+n⟩⟩]

theorem atoms_eq {k : Axis} {p q u v s t a b c h r : Shift}
    (e : a.weight*duo i j p q+b.weight*duo i k u v+
      (c.weight*duo j k s t+h.weight*mark)=r.weight*ask n) :
    Chunk.total (atoms i j k p q u v s t a b c h r n)=0 := by
  have l : (Shift.mk true (40000+n)).weight=2^(40000+n) := rfl
  have g : (0:Int)=a.weight*duo i j p q+b.weight*duo i k u v+
      (c.weight*duo j k s t+h.weight*mark)+(-r.weight)*ask n := by
    rw [e,Int.neg_mul];omega
  rw [g]
  simp only [atoms,Chunk.total_step,Chunk.val,token,Shift.act,Shift.changeSign,l,
    duo,ask,Int.mul_add,Int.mul_assoc,Int.add_assoc]
  simp only [Chunk.total,List.map_nil,List.sum_nil,Int.add_zero]
end Fixed.Low
