import SlMeet
namespace Shift.Count

def highDen (w : Nat) := 2*(w.log2-reserve w.log2-6)
def lowDen (w : Nat) := 2*w.log2+6

variable {cost : Nat → Nat} {x t : Nat}

theorem point_upper (model : Between cost) (hx : x ∈ oddWords t)
    (hr : reserve (t+2).log2 < (t+2).log2) :
    highDen (t+2)*cost x ≤ t+2 := by
  have h := odd_word.mp hx
  obtain ⟨a,ok,has,bd⟩ := positive_rate h.2.1 h.2.2 hr
  refine Nat.le_trans (Nat.mul_le_mul_left _ (model.usesPositive x a ok has)) ?_
  unfold highDen
  rw [show 2*((t+2).log2-reserve (t+2).log2-6)*a.length =
    ((t+2).log2-reserve (t+2).log2-6)*(2*a.length) by ac_rfl]
  exact bd

theorem more_gates {g h : Nat} {x : Int} (prev : Makes g x) (ge : g ≤ h) :
    Makes h x := by
  obtain ⟨xs,hx,hg,he⟩ := prev
  exact ⟨xs,hx,Nat.le_trans hg ge,he⟩

theorem point_lower (model : Between cost) (hx : x ∈ oddWords t)
    (outside : x ∉ cheap t (cheapCut (t+2))) :
    t+2 < lowDen (t+2)*cost x := by
  have ho := (odd_word.mp hx).2.2
  have h : cheapCut (t+2) < cost x := Nat.lt_of_not_ge
    (fun hle => outside (cheap_spec.mpr ⟨hx,more_gates (model.feasible x ho) hle⟩))
  rw [cheapCut, Nat.div_lt_iff_lt_mul (by omega)] at h
  unfold lowDen
  rw [Nat.mul_comm]
  exact h

theorem sum_bound {f : Nat → Nat} {b w : Nat} {l : List Nat}
    (h : ∀ x ∈ l, b*f x ≤ w) :
    b * (l.map f).sum ≤ w*l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_succ]
    omega

theorem mass_bound {f : Nat → Nat} {b w : Nat} {l E : List Nat}
    (hl : l.Nodup) (h : ∀ x ∈ l, x ∉ E → w < b*f x) :
    w*l.length ≤ b * (l.map f).sum + w*E.length := by
  classical
  let pred : Nat → Bool := fun x => decide (x ∈ E)
  suffices h0 : w*l.length ≤ b * (l.map f).sum + w*(l.filter pred).length by
    have h₁ : l.filter pred ⊆ E := by
      intro x hx
      simpa [pred] using (List.mem_filter.mp hx).2
    exact Nat.le_trans h0 (Nat.add_le_add_left (Nat.mul_le_mul_left w
      ((hl.sublist List.filter_sublist).length_le_of_subset h₁)) _)
  clear hl
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add b,Nat.mul_succ w,
        List.filter_cons]
    by_cases he : a ∈ E
    · rw [ite_eq_left (by simpa [pred] using he), List.length_cons,Nat.mul_succ]
      omega
    · have lo := h a (by simp) he
      rw [ite_eq_right (by simpa [pred] using he)]
      omega

end Shift.Count
