import GaPerm
namespace Fixed.Tri
open Low Ratios
variable {m i j t : Nat} {x : Int} {N : Net}

theorem C_inj (hi : i<4*m+15) (hj : j<4*m+15) (e : C m i=C m j) : i=j := by
  have f := spaced_eq (cal_sp hi) (cal_sp hj) e
  simp only [cal,z,Nat.pow_zero,Nat.one_mul,List.cons.injEq] at f
  unfold Q at f;omega

theorem same_gap (hi : i<4*m+15) (hj : j<4*m+15) (ne : i≠j)
    (u : Tile x) (l : 2≤u.gap) (b : Inc (cal m i) u.pos u.gap)
    (e : Seen (cal m j) x) : u.gap=p m i ∧ u.gap=p m j := by
  obtain ⟨v,h,q⟩ := e
  exact cal_diff hi hj ne b (by rw [u.same v l h];exact q)

namespace Net
variable (g : N.Run Gate m)
include g
theorem Run.panel (ht : t<4*m+15) (hi : i<4*m+15)
    (e : C m i=(N.pad t).out) :
    Seen (cal m i) (N.S (owner t)) ∧
    (∀ v, (N.pad t).Hits v → ∃ n, Nonempty (Part (cal m i) v n)) :=
  (g.install _ ht).seed_part (un (g.source _ (op_range ht))) (Part.whole (cal_sp hi).far e rfl)

theorem Run.only (hi : i<4*m+15) (ht : t<m) (e : C m i=N.Z t) :
    ∃ a, a<2 ∧ ∀ j<4*m+15, i≠j → ¬Seen (cal m j) (N.S a) := by
  obtain ⟨A,B,h,k,pA,pB,w⟩ := g.Rtile ht (cal_sp hi).far rfl e
  by_cases c : A.gap=p m i
  · refine ⟨1,by decide,?_⟩
    intro j hj ne q
    have eq := (same_gap hi hj ne B k pB q).1
    exact w (cal_unique hi pA (by rwa [c,←eq]))
  refine ⟨0,by decide,?_⟩
  intro j hj ne q
  exact c (same_gap hi hj ne A h pA q).1

theorem Run.seenZ (ht : t<m) (hi : i<4*m+15)
    (e : C m i=N.Z t) (a : Nat) (ha : a<2) : Seen (cal m i) (N.S a) := by
  obtain ⟨A,B,h,k,pA,pB,w⟩ := g.Rtile ht (cal_sp hi).far rfl e
  rcases show a=0 ∨ a=1 by omega with rfl|rfl
  · exact ⟨A,h,pA⟩
  exact ⟨B,k,pB⟩

end Net
end Fixed.Tri
