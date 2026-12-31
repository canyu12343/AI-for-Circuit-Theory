import FgVisible
namespace Fixed.Low
open Ratios
open Probes (Block)
variable {N : Net} {m i t : Nat}

namespace Guide
variable (P : Guide N)

def B (i : Nat) := if i%2=0 then P.j else P.k
def C (i : Nat) := if i%2=0 then P.k else P.j
def U (i : Nat) := if i%2=0 then P.u else P.v
def W (i : Nat) := if i%2=0 then P.w else -P.w

theorem side (i : Nat) : P.B (i+1)=P.C i := by
  unfold B C
  split <;> split <;> first | rfl | omega

theorem order (i : Nat) : P.i ≠ P.B i ∧ P.i ≠ P.C i ∧ P.B i≠P.C i := by
  unfold B C
  split
  · exact ⟨P.ij,P.ik,P.jk⟩
  exact ⟨P.ik,P.ij,P.jk.symm⟩

theorem firstSide (i : Nat) : Dyadic (N.b i) (unit (P.B i)) := by
  unfold Net.b B
  split
  · exact P.mid
  exact P.right

theorem nextSide (i : Nat) : Dyadic (N.c i) (unit (P.C i)) := by
  unfold Net.c C
  split
  · exact P.right
  exact P.mid

theorem here (i : Nat) : Direction P.i (P.B i) (N.alt i) (P.U i) := by
  unfold Net.alt B U
  split
  · exact P.first
  exact P.second

theorem there (i : Nat) : Direction (P.B i) (P.C i) (N.pair 2) (P.W i) := by
  unfold B C W
  split
  · exact P.third
  exact P.third.rev

theorem firstX (h : N.Run Gate m) : Direction P.i (P.B 0) (N.X 0) (P.U 0) := by
  rw [h.start];exact P.first

theorem values (h : N.Run Gate m) (hi : i < m) :
    (∃ e, Direction P.i (P.B i) (N.X i) e) ∧
    (∃ f, Direction P.i (P.C i) (N.Y i) f) ∧
    (∃ g, Direction (P.B i) (P.C i) (N.Z i) g) ∧
    (∃ u, Direction P.i (P.C i) (N.X (i+1)) u) := by
  refine ⟨?_,Direction.make (h.makeY i hi) P.left (P.nextSide i),
    Direction.make (h.makeZ i hi) (P.firstSide i) (P.nextSide i),
    Direction.make (h.makeX i hi) P.left (P.nextSide i)⟩
  cases i with
  | zero => exact ⟨_,P.firstX h⟩
  | succ i =>
    rw [P.side]
    exact Direction.make (h.makeX i (by omega)) P.left (P.nextSide i)

include P in
theorem ends (h : N.Run Gate m) (hi : i < m) (r : Axis)
    (found : (N.tests i r).uses (ask t)) :
    (N.tests i r).last=ask t := by
  obtain ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩,⟨_,n⟩⟩ := P.values h hi
  obtain ⟨ab,ac,bc⟩ := P.order i
  have both : (N.tests i r).left ≠ ask t ∧ (N.tests i r).right ≠ ask t := by
    rcases tri r with rfl|rfl|rfl
    · exact ⟨x.joined y ab ac bc (h.one _ hi).1 _,
        (P.there i).withTag bc P.tag (h.one _ hi).2.1 _⟩
    · exact ⟨y.rev.joined z.rev ac.symm bc.symm ab (h.two _ hi).1 _,
        (P.here i).withTag ab P.tag (h.two _ hi).2.1 _⟩
    · exact ⟨x.rev.joined z ab.symm bc ac (h.three _ hi).1 _,
        n.withTag ac P.tag (h.three _ hi).2.1 _⟩
  rcases found with e|e|e
  · exact (both.1 e.symm).elim
  · exact (both.2 e.symm).elim
  · exact e.symm
end Guide
end Fixed.Low
