import SqPackFrame
import SkThreshold
namespace Single.Square.Web
variable {W : Web} {F : Nat → List Nat} {t ids : List Nat} {items : List Item}
  {n D : Nat}

/-- Remove a singleton or two occurrences of one physical gate. -/
theorem Inventory.decode (R : W.Realized t F) (h : Inventory t ids items) :
    ∃ vs, W.Independent vs ∧ Paid F items vs ∧ items.length ≤ ids.length + vs.length := by
  suffices ∀ k, ∀ ids : List Nat, ids.length = k → ∀ l, Inventory t ids l →
      ∃ vs, W.Independent vs ∧ Paid F l vs ∧ l.length ≤ ids.length + vs.length from
    this _ _ rfl _ h
  intro k
  induction k with
  | zero =>
    intro ids e l g
    have nil : ids=[] := List.eq_nil_of_length_eq_zero e
    subst ids
    cases l with
    | nil => exact ⟨[],⟨by simp,List.Pairwise.nil⟩,by intro v m; contradiction,Nat.le_refl 0⟩
    | cons x xs => exact (List.not_mem_nil (g.charge x List.mem_cons_self)).elim
  | succ k ih =>
    intro ids d l g
    cases l with
    | nil => exact ⟨[],⟨by simp,List.Pairwise.nil⟩,by intro v m; contradiction,Nat.zero_le _⟩
    | cons x rest =>
      have z := g.charge x List.mem_cons_self
      have len : (ids.erase x.1).length = k := by rw [List.length_erase_of_mem z,d]; omega
      by_cases other : ∃ y ∈ rest, x.1 = y.1
      · obtain ⟨y,my,e⟩ := other
        let r := rest.erase y
        have perm : (x::rest).Perm (x::y::r) := List.Perm.cons x (List.perm_cons_erase my)
        have h' := g.perm perm
        obtain ⟨v,tw⟩ := h'.twin R e
        have tail : r.Sublist (x::y::r) := (List.Sublist.refl r).cons y |>.cons x
        obtain ⟨vs,ind,pay,b⟩ := ih _ len r (h'.rest tail (h'.only_two R e))
        obtain ⟨iv,pv⟩ := h'.pack R tw ind pay
        refine ⟨v::vs,iv,pv.up perm.symm.subset,?_⟩
        rw [perm.length_eq]
        simp only [List.length_cons]
        omega
      · have no : ∀ y ∈ rest, y.1 ≠ x.1 := fun y m e => other ⟨y,m,e.symm⟩
        have tail : rest.Sublist (x::rest) := (List.Sublist.refl rest).cons x
        obtain ⟨vs,ind,pay,b⟩ := ih _ len rest (g.rest tail no)
        refine ⟨vs,ind,pay.up tail.subset,?_⟩
        rw [List.length_cons]
        omega

theorem Realized.floor (R : W.Realized t F) (sz : t.length = 2^D)
    (p : Solves t D n) : ∃ vs, W.Independent vs ∧ t.length ≤ 1+n+vs.length := by
  obtain ⟨c,o,ho,e,d⟩ := p
  obtain ⟨_,q,perm,_,co⟩ := unfold_of_tight R.spaced sz c ho d e
  have nd : q.leaves.Nodup := perm.symm.nodup (R.spaced.imp (by intro a b h;omega))
  have gd : (Board.mk (·∈t) (fun _ => false) (fun _ _ => False)
      (by simp)).Good q.leaves :=
    ⟨nd,fun _ h => perm.subset h⟩
  have inv : Inventory t (List.range n) q.trace := by
    constructor
    · rintro ⟨i,s⟩ m
      exact List.mem_range.mpr (co.index _ _ m)
    · rintro ⟨i,s⟩ m
      exact ⟨(gd.cut m).1,(Tree.cut m).2.1,fun _ h => (gd.cut m).2 _ h⟩
    · exact disjoint_same nd
    · rintro ⟨i,s⟩ m ⟨j,r⟩ k eq
      change i=j at eq
      subst j
      exact co.same i s r m k
  obtain ⟨vs,ind,_,b⟩ := inv.decode R
  have len := gate_count q
  rw [List.length_range] at b
  rw [perm.length_eq] at len
  exact ⟨vs,ind,by omega⟩

#print axioms Inventory.decode
#print axioms Realized.floor
end Single.Square.Web
