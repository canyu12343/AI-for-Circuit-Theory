import GaSize
namespace Fixed.Tri
open Low Ratios
variable {m a : Nat} {f : Slots m → Slots m}

def group (m : Nat) {a : Nat} (ha : a<2*m+3) (i : Fin (count a)) : Slots m :=
  ⟨base a+i.val,by have := base_bound ha;omega⟩
theorem owner_group (ha : a<2*m+3) (i : Fin (count a)) :
    owner (group m ha i).val=a := index i.isLt

theorem group_inj (ha : a<2*m+3) : Function.Injective (group m ha) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def Stable (f : Slots m → Slots m) :=
    ∀ i j, owner i.val=owner j.val → owner (f i).val=owner (f j).val

theorem Stable.le (u : Stable f) (inj : Function.Injective f) (i : Slots m) :
    count (owner i.val) ≤ count (owner (f i).val) := by
  let p:=group m (op_range i.isLt)
  have spec (j) : base (owner (f i).val) ≤ (f (p j)).val ∧
      (f (p j)).val < base (owner (f i).val)+count (owner (f i).val) := by
    have e:=own (f (p j)).val
    rwa [u _ i (owner_group _ _)] at e
  let s : Fin (count (owner i.val)) → Fin (count (owner (f i).val)) := fun j =>
      ⟨(f (p j)).val-base (owner (f i).val),by have := spec j;omega⟩
  apply bounded_card s
  intro j k h
  have g := congrArg Fin.val h
  dsimp only [s] at g
  have := spec j
  have := spec k
  apply group_inj (op_range i.isLt)
  apply inj
  apply Fin.ext
  change (f (p j)).val=(f (p k)).val
  omega

theorem preserve {n : Nat} {g : Fin n → Fin n} (inj : Function.Injective g)
    (size : Fin n → Nat) (inc : ∀ i,size i≤size (g i)) (i : Fin n) :
    size i=size (g i) := by
  let L := (List.finRange n).filter (fun j => decide (size i < size j))
  have sub : ∀ j∈L, g j∈L := by
    intro j h
    apply List.mem_filter.mpr
    exact ⟨List.mem_finRange _,decide_eq_true
      (Nat.lt_of_lt_of_le (of_decide_eq_true (List.mem_filter.mp h).2) (inc j))⟩
  have nd : L.Nodup := (List.nodup_finRange n).sublist (List.filter_sublist)
  apply Classical.byContradiction
  intro bad
  have lt : size i<size (g i) := by have := inc i;omega
  have ni : i∉L := fun e => (Nat.lt_irrefl _) (of_decide_eq_true (List.mem_filter.mp e).2)
  have nd' : ((i::L).map g).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq=>ne (inj eq)) (List.nodup_cons.mpr ⟨ni,nd⟩))
  have b := nd'.length_le_of_subset (l₂:=L) (by
    intro j h
    obtain ⟨k,a,rfl⟩ := List.mem_map.mp h
    rcases List.mem_cons.mp a with rfl|e
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true lt⟩
    exact sub _ e)
  simp at b;omega
end Fixed.Tri
