import GcSingle
import GcLocal

namespace Fixed.Tri
open Low Ratios
open Probes (Block)
variable {m i j k n : Nat} {N : Net}

theorem cannotShare (g : N.Run Gate m) (hk : k<2*m)
    (hi : i<2*m) (hj : j<2*m)
    (p : supply (N.test k) (T m i)) (q : supply (N.test k) (T m j)) :
    i=j := by
  have e := g.edge hk
  have u := un (g.single hk)
  have f := Few.join e.1 u u
  have r := e.2.2
  rcases p with p|p <;> rcases q with q|q
  · exact T_inj hi hj (p.symm.trans q)
  · rw [p,q] at r
    exact cannotPair hi hj f r
  · rw [p,q] at r
    exact (cannotPair hj hi f r).symm
  exact T_inj hi hj (p.symm.trans q)

structure Allocated (N : Net) (m : Nat) (f : Nat → Nat) : Prop where
  names : Labeled N m
  small : ∀ i<2*m,f i<2*m
  inject : ∀ i<2*m,∀ j<2*m,f i=f j → i=j
  matchUp : ∀ i<2*m,supply (N.test i) (T m (f i))

theorem allocate (g : N.Run Gate m) (ok : N.Has m) :
    ∃ f, Allocated N m f := by
  have every : ∀ i : Fin (2*m), ∃ j : Fin (2*m), supply (N.test j.val) (T m i.val) := by
    intro i
    obtain ⟨j,h,e⟩:=exists_test g ok i.isLt
    exact ⟨⟨j,h⟩,e⟩
  obtain ⟨v,hv⟩ := Classical.axiomOfChoice every
  have inj : Function.Injective v := by
    intro i j h
    exact Fin.ext (cannotShare g (v i).isLt i.isLt j.isLt (hv i) (by rw [h];exact hv j))
  obtain ⟨p,q⟩ := Classical.axiomOfChoice (fill inj)
  let f (i : Nat) := if h : i<2*m then (p ⟨i,h⟩).val else 0
  refine ⟨f, (first g ok).names,?_,?_,?_⟩
  · intro i hi;simp [f,hi]
  · intro i hi j hj e
    simp [f,hi,hj] at e
    have l : (⟨i,hi⟩:Fin (2*m))=⟨j,hj⟩ := by
      rw [←q ⟨i,hi⟩,←q ⟨j,hj⟩,show p ⟨i,hi⟩=p ⟨j,hj⟩ from Fin.ext e]
    exact congrArg Fin.val l
  intro i hi
  have u := hv (p ⟨i,hi⟩)
  rw [q] at u
  unfold f;rw [dite_eq_left hi];exact u

#print axioms allocate
#print axioms linkGaps
#print axioms test_mode
end Fixed.Tri
