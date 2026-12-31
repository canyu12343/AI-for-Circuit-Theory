import GaCal
namespace Fixed.Tri
open Low Ratios
variable {m i j t : Nat} {x : Int} {N : Net}

def Request (m : Nat) (i : Slots m) := C m i.val
def Station (N : Net) (m : Nat) (i : Slots m) := (N.pad i.val).out

theorem request_inj (m : Nat) : Function.Injective (Request m) :=
  fun {i j} e => Fin.ext (C_inj i.isLt j.isLt e)

namespace Net
variable (g : N.Run Gate m) (w : N.Has m)
include g w

theorem Run.noZ (hi : i<4*m+15) (ht : t<m) (e : C m i=N.Z t) : False := by
  obtain ⟨a,ha,blocked⟩ := g.only hi ht e
  have ar : a<2*m+3 := by omega
  have r := pair_len a
  let J := group m ar
  apply impossible_both (G:=Station N m) (request_inj m) ⟨i,hi⟩
    (J ⟨0,by omega⟩) (J ⟨1,by omega⟩) (fun q=> Nat.zero_ne_one (congrArg Fin.val (group_inj ar q)))
  · intro k ne
    have n : i≠k.val := fun h => ne (Fin.ext h.symm)
    rcases g.prime (cal_sp k.isLt).far rfl (cal_unique k.isLt) (w.1 _ k.isLt) with
      ⟨j,hj,u⟩|⟨j,hj,u⟩
    · exact ⟨⟨j,hj⟩,u⟩
    exact (blocked _ k.isLt n (g.seenZ hj k.isLt u a ha)).elim
  intro k ne
  have bad (j) (q : C m k.val=(N.pad (J j).val).out) : False := by
    have s := (g.panel (J j).isLt k.isLt q).1
    rw [show owner (J j).val=a from owner_group _ _] at s
    exact blocked _ k.isLt (fun h=> ne (Fin.ext h.symm)) s
  exact ⟨bad _,bad _⟩

theorem Run.bijection :
    ∃ f : Slots m → Slots m, Function.Injective f ∧
      ∀ t,C m (f t).val=(N.pad t.val).out := by
  apply cover (Request m) (Station N m) (request_inj m)
  intro i
  rcases g.prime (cal_sp i.isLt).far rfl (cal_unique i.isLt) (w.1 _ i.isLt) with
    ⟨j,hj,u⟩|⟨j,hj,u⟩
  · exact ⟨⟨j,hj⟩,u⟩
  exact (g.noZ w i.isLt hj u).elim
end Net
end Fixed.Tri
