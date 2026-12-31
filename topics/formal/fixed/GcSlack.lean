import GcSum
namespace Fixed.Tri
open Ratios Low Provide
variable {m n i j : Nat} {N : Net} {f : Nat → Nat}

namespace Allocated
variable (a : Allocated N m f)
include a

theorem paid (hn : n≤2*m) :
    ((List.range n).map f).Nodup ∧ ∀ x∈(List.range n).map f,x<2*m := by
  constructor
  · refine List.pairwise_map.mpr ((List.nodup_range (n:=n)).imp_of_mem ?_)
    intro x y p q ne eq
    have := List.mem_range.mp p
    have := List.mem_range.mp q
    exact ne (a.inject x (by omega) y (by omega) eq)
  intro x u
  obtain ⟨i,t,rfl⟩ := List.mem_map.mp u
  exact a.small _ (Nat.lt_of_lt_of_le (List.mem_range.mp t) hn)

theorem le (hn : n≤2*m) : used m f n≤ideal m n :=
  max_bill (a.paid hn).1 (a.paid hn).2 n (by simp)

theorem full : used m f (2*m)=ideal m (2*m) := by
  have sur : ∀ i<2*m,∃ k<2*m,f k=i := by
    let q : Fin (2*m) → Fin (2*m) := fun t=>⟨f t.val,a.small _ t.isLt⟩
    have inj : Function.Injective q := fun {u v} e =>
      Fin.ext (a.inject _ u.isLt _ v.isLt (congrArg Fin.val e))
    intro i hi
    obtain ⟨k,e⟩:=fill inj ⟨i,hi⟩
    exact ⟨k.val,k.isLt,congrArg Fin.val e⟩
  apply bill_sum
  have p := (a.paid (Nat.le_refl _)).1
  have s : ((List.range (2*m)).map (turn m)).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp_of_mem (by
      intro i j hi hj ne eq
      exact ne ((turn_back (List.mem_range.mp hi)).symm.trans
        ((congrArg (turn m) eq).trans (turn_back (List.mem_range.mp hj))))))
  rw [List.perm_ext_iff_of_nodup p s]
  intro i
  constructor
  · intro h
    have l := (a.paid (Nat.le_refl _)).2 i h
    exact List.mem_map.mpr ⟨turn m i,List.mem_range.mpr (turn_bound l),turn_back l⟩
  intro h
  obtain ⟨j,v,rfl⟩:=List.mem_map.mp h
  obtain ⟨k,hk,q⟩:=sur _ (turn_bound (List.mem_range.mp v))
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,q⟩

end Allocated
end Fixed.Tri
