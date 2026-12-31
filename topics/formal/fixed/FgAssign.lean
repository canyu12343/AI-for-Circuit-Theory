import FgRow
namespace Fixed.Low
open Ratios
variable {m i j : Nat} {N : Net}

theorem ask_inj (h : ask i=ask j) : i=j := by
  have p : (2:Int)^(40000+i)=(2:Int)^(40000+j) :=
    Int.eq_of_mul_eq_mul_right (by decide : unit 0 ≠ 0) (Int.add_left_cancel h)
  rcases Nat.lt_trichotomy i j with a|e|a
  · have k := Int.pow_lt_pow_of_lt (by decide : (1:Int)<2)
      (show 40000+i<40000+j by omega)
    exact (Int.ne_of_lt k p).elim
  · exact e
  · have k := Int.pow_lt_pow_of_lt (by decide : (1:Int)<2)
      (show 40000+j<40000+i by omega)
    exact (Int.ne_of_lt k p.symm).elim

theorem noFew {n : Nat} (h : Few (ask i) n) (lt : n<4) : False := by
  rw [ask_eq] at h
  have x := h.enough (ask_far i) (Dyadic.same _)
  exact Nat.not_le_of_gt lt x

def select (N : Net) (j : Nat) := (N.tests (j/3) ⟨j%3,by omega⟩).last
theorem atSelect (N : Net) (i : Nat) (r : Axis) :
    select N (3*i+r.val)=(N.tests i r).last := by
  unfold select
  rw [show (3*i+r.val)/3=i by omega]
  have f : (⟨(3*i+r.val)%3,by omega⟩ : Axis)=r := Fin.ext (by simp)
  rw [f]

theorem whereAsk (g : Guide N) (h : N.Run Gate m) (ok : N.Has m) (lt : i<3*m) :
    ∃ j : Fin (3*m), ask i=select N j.val := by
  rcases ok.2 i lt with e|e|q|⟨r,hr,a⟩
  · exact (noFew (i:=i) (e.symm ▸ Few.one) (by decide)).elim
  · exact (noFew (i:=i) (by rw [e];exact h.dFew) (n:=2) (by decide)).elim
  · obtain ⟨k,t|t|t⟩ := q
    · exact (noFew (i:=i) (by rw [t];exact h.initFew _) (n:=2) (by decide)).elim
    · rcases tri k with rfl|rfl|rfl
      · exact (g.first.excludes g.ij i t.symm).elim
      · exact (g.second.excludes g.ik i t.symm).elim
      · exact (g.third.excludes g.jk i t.symm).elim
    · exact (g.noPad _ _ t).elim
  obtain ⟨_,⟨_,y⟩,⟨_,z⟩,⟨_,n⟩⟩ := g.values h hr
  obtain ⟨_,ac,bc⟩ := g.order r
  rcases a with e|e|e|⟨k,t⟩
  · exact (n.excludes ac i e.symm).elim
  · exact (y.excludes ac i e.symm).elim
  · exact (z.excludes bc i e.symm).elim
  refine ⟨⟨3*r+k.val,by omega⟩,?_⟩
  rw [atSelect]
  exact (g.ends h hr k t).symm

theorem allLast (g : Guide N) (h : N.Run Gate m) (ok : N.Has m)
    (hi : i < m) (r : Axis) :
    ∃ j, (N.tests i r).last=ask j := by
  obtain ⟨p,_,eq⟩ := cover (fun i : Fin (3*m) => ask i.val)
    (fun j => select N j.val) (fun _ _ e => Fin.ext (ask_inj e))
    (fun i => whereAsk g h ok i.isLt)
  have u := eq ⟨3*i+r.val,by omega⟩
  rw [atSelect] at u
  exact ⟨_,u.symm⟩

#print axioms allLast
end Fixed.Low
