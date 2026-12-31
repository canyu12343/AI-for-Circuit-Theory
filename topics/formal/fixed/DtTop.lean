import DtCount

namespace Fixed.Two

/-- Sum of the largest at most k charges, written as a recurrence to
    avoid choosing an ordering among tied requests. -/
def top (w : Nat) : Nat → List Int → Nat
  | _, [] => 0
  | 0, _::_ => 0
  | k+1, t::ts => max (top w (k+1) ts) (q w t+top w k ts)

variable {w k : Nat} {ts us : List Int}

@[simp] theorem top_zero (w : Nat) (ts : List Int) : top w 0 ts=0 := by
  cases ts <;> rfl

@[simp] theorem charge_cons (w : Nat) (t : Int) (ts : List Int) :
    charge w (t::ts)=q w t+charge w ts := by simp [charge]

theorem top_full (w k : Nat) (ts : List Int) : top w k ts ≤ charge w ts := by
  induction ts generalizing k with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [top,charge_cons]
      have := ih k
      have := ih (k+1)
      omega

theorem top_cap (w k : Nat) (ts : List Int) : top w k ts≤k*w := by
  induction ts generalizing k with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [top]
      have a := ih k
      have b := ih (k+1)
      have c := q_le w t
      rw [Nat.succ_mul] at b ⊢
      omega

theorem top_mono {k l : Nat} (h : k≤l) (w : Nat) (ts : List Int) :
    top w k ts≤top w l ts := by
  induction ts generalizing k l with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases l with
      | zero => omega
      | succ l =>
        simp only [top]
        have a := ih h
        have b := ih (show k≤l by omega)
        omega

theorem top_max (d : us.Nodup) (sub : us ⊆ ts) (n : us.length≤k) (w : Nat) :
    charge w us≤top w k ts := by
  induction ts generalizing k us with
  | nil =>
    have e : us=[] := by
      cases us with
      | nil => rfl
      | cons t us => exact (List.not_mem_nil (sub List.mem_cons_self)).elim
    subst us
    exact Nat.le_refl _
  | cons t ts ih =>
    cases k with
    | zero =>
      have e : us=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst us
      exact Nat.le_refl _
    | succ k =>
      rw [top]
      by_cases m : t∈us
      · have perm := List.perm_cons_erase m
        have ne := (List.nodup_cons.mp (perm.nodup_iff.mp d)).1
        have s : us.erase t ⊆ ts := by
          intro u h
          rcases List.mem_cons.mp (sub (List.mem_of_mem_erase h)) with z|z
          · exact (ne (z ▸ h)).elim
          exact z
        have c := ih (d.erase t) s (k:=k) (by rw [List.length_erase_of_mem m];omega)
        have eq : charge w us=charge w (t::us.erase t) := sum_reorder (perm.map (q w))
        rw [eq,charge_cons]
        omega
      have s : us ⊆ ts := by
        intro u h
        rcases List.mem_cons.mp (sub h) with z|z
        · exact (m (z ▸ h)).elim
        exact z
      exact Nat.le_trans (ih d s n) (Nat.le_max_left _ _)

/-- The top sum is attained by an actual subset when the input is distinct. -/
theorem top_attained (d : ts.Nodup) (k w : Nat) :
    ∃ us, us.Nodup ∧ us ⊆ ts ∧ us.length≤k ∧ charge w us=top w k ts := by
  induction ts generalizing k with
  | nil => exact ⟨[],by simp,by simp,Nat.zero_le _,rfl⟩
  | cons t ts ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
    cases k with
    | zero => exact ⟨[],by simp,by simp,Nat.zero_le _,rfl⟩
    | succ k =>
      rw [top]
      rcases Nat.le_total (top w (k+1) ts) (q w t+top w k ts) with l|l
      · obtain ⟨v,a,b,c,e⟩ := ih nd k
        refine ⟨t::v,List.nodup_cons.mpr ⟨fun p => ne (b p),a⟩,?_,?_,?_⟩
        · intro u h
          rcases List.mem_cons.mp h with rfl|h
          · exact List.mem_cons_self
          exact List.mem_cons.mpr (.inr (b h))
        · rw [List.length_cons];omega
        rw [charge_cons,e,Nat.max_eq_right l]
      obtain ⟨v,a,b,c,e⟩ := ih nd (k+1)
      exact ⟨v,a,fun _ p => List.mem_cons.mpr (.inr (b p)),c,e.trans (Nat.max_eq_left l).symm⟩

#print axioms top_max
#print axioms top_attained
end Fixed.Two
