import Std

/- A formal consequence of the short-word independence lemma.
   The endpoints of a pair are distinct letters. Its exponent is the exponent
   of the first coefficient minus that of the second. Signs may be arbitrary.
   In a projected zero sum, a coordinate carried by exactly two words forces
   the same exponent on both words. A missing third endpoint is also detected. -/
namespace Fixed.Ratios

abbrev Axis := Fin 3

structure Pair where
  left : Axis
  right : Axis
  exp : Int
deriving DecidableEq, Repr

namespace Pair

def present (P : Pair) (i : Axis) := i = P.left ∨ i = P.right

def atExp (P : Pair) (d : Int) (i : Axis) (e : Int) :=
  (i = P.left ∧ e = d+P.exp) ∨ (i = P.right ∧ e = d)

def rev (P : Pair) : Pair := ⟨P.right,P.left,-P.exp⟩

/-- Exponent matching on coordinates present in at most two pairs.
    If all three use it, leave that coordinate unconstrained. -/
def touch (P Q R : Pair) (x y z : Int) :=
  ∀ i e, P.atExp x i e → Q.atExp y i e ∨ R.atExp z i e ∨ (Q.present i ∧ R.present i)

def link (P Q R : Pair) :=
  ∃ x y z, P.touch Q R x y z ∧ Q.touch R P y z x ∧ R.touch P Q z x y

theorem rev_at (P : Pair) (d : Int) (i : Axis) (e : Int) :
    P.rev.atExp (d+P.exp) i e ↔ P.atExp d i e := by
  simp only [rev,atExp,Int.add_neg_cancel_right,Or.comm]

theorem link.turn {P Q R : Pair} (h : P.link Q R) : Q.link R P := by
  obtain ⟨x,y,z,hp,hq,hr⟩ := h
  exact ⟨y,z,x,hq,hr,hp⟩

theorem link.flipFirst {P Q R : Pair} (h : P.link Q R) : P.rev.link Q R := by
  obtain ⟨x,y,z,hp,hq,hr⟩ := h
  refine ⟨x+P.exp,y,z,?_,?_,?_⟩
  · exact fun i e h0 => hp i e ((rev_at P x i e).mp h0)
  · intro i e hi
    rcases hq i e hi with H | H | ⟨H,K⟩
    · exact .inl H
    · exact .inr (.inl ((rev_at P x i e).mpr H))
    · exact .inr (.inr ⟨H,K.symm⟩)
  · intro i e hi
    rcases hr i e hi with H | H | ⟨H,K⟩
    · exact .inl ((rev_at P x i e).mpr H)
    · exact .inr (.inl H)
    · exact .inr (.inr ⟨H.symm,K⟩)

def edge (P : Pair) (i j : Axis) : Prop :=
    P.left = i ∧ P.right = j ∨ P.left = j ∧ P.right = i

variable {a b c : Axis} {x y z : Int}

theorem incidence {Q : Pair} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : (Pair.mk a c y).link (Pair.mk b c z) Q) : Q.edge a b := by
  obtain ⟨u,v,w,hp,hq,_⟩ := h
  have ha := hp a (u+y) (.inl ⟨rfl,rfl⟩)
  have hb := hq b (v+z) (.inl ⟨rfl,rfl⟩)
  simp only [atExp,present,ab,ac,ab.symm,bc, false_and,false_or,or_false,
    and_false] at ha hb
  unfold edge
  rcases ha with ⟨h,_⟩|⟨h,_⟩ <;> rcases hb with ⟨g,_⟩|⟨g,_⟩
  · exact (ab (h.trans g.symm)).elim
  · exact .inl ⟨h.symm,g.symm⟩
  · exact .inr ⟨g.symm,h.symm⟩
  · exact (ab (h.trans g.symm)).elim

/-- The log-ratio equation from three independently shifted slots. -/
theorem triangle (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : (Pair.mk a b x).link (Pair.mk a c y) (Pair.mk b c z)) :
    y = x + z := by
  obtain ⟨u,v,w,hp,hq,_⟩ := h
  have ha := hp a (u+x) (.inl ⟨rfl,rfl⟩)
  have hb := hp b u (.inr ⟨rfl,rfl⟩)
  have hc := hq c v (.inr ⟨rfl,rfl⟩)
  simp [atExp,present,ab,ac,bc,ab.symm,ac.symm,bc.symm] at ha hb hc
  omega

end Pair
end Fixed.Ratios
