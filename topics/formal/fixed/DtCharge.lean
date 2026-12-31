import DtSqueeze

namespace Fixed.Two

/-- Largest positive binary distance of a width-w request, zero if absent.
    In particular 3 is charged at 2 even though it can also use 1. -/
def q : Nat → Int → Nat
| 0, _ => 0
| n+1, t => if t=2^(n+1)+1 ∨ t=2^(n+1)-1 then n+1 else q n t

variable {t : Int} {w i : Nat} {l : List Int}

theorem q_le (w : Nat) (t : Int) : q w t ≤ w := by
  induction w with
  | zero => exact Nat.le_refl _
  | succ w ih => rw [q];split <;> omega

theorem q_binary (u : 0<q w t) : Binary t (q w t) := by
  induction w with
  | zero => exact (Nat.lt_irrefl 0 u).elim
  | succ w ih =>
    rw [q] at *
    split at u <;> rename_i h
    · rw [ite_eq_left h]
      exact h
    rw [ite_eq_right h]
    exact ih u

theorem q_max (h : Binary t i) (u : i≤w) : i≤q w t := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [q]
    split
    · exact u
    rename_i z
    have b : i≠w+1 := by rintro rfl;exact z h
    exact ih (by omega)

theorem charge_bound {f : Int → Nat} (h : ∀ t∈l, f t≤w) :
    (l.map f).sum≤l.length*w := by
  induction l with
  | nil => simp
  | cons a ts ih =>
    have v := ih (fun t m => h t (by simp [m]))
    have b := h a (by simp)
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

theorem charge_mono {f g : Int → Nat} (h : ∀ t∈l, f t≤g t) :
    (l.map f).sum≤(l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a ts ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun t m => h t (by simp [m])))

theorem sum_reorder {u v : List Nat} (e : u.Perm v) : u.sum=v.sum := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ i j => exact i.trans j

/-- At each positive distance there are at most two different requests. -/
theorem binary_budget {f : Int → Nat} (nd : l.Nodup)
    (a : ∀ t∈l, f t≤w) (h : ∀ t∈l, 0<f t → Binary t (f t)) :
    (l.map f).sum≤w*(w+1) := by
  induction w generalizing l with
  | zero => simpa using charge_bound a
  | succ w ih =>
    let p := fun t => decide (f t=w+1)
    let u := l.filter p
    let v := l.filter (fun t => !p t)
    have perm : (u++v).Perm l := List.filter_append_perm p l
    have nel : ∀ t∈u, t∈l ∧ f t=w+1 := by
      intro t m
      simpa [u,p] using m
    have rest : ∀ t∈v, t∈l ∧ f t≠w+1 := by
      intro t m
      simpa [v,p] using m
    have last : u.length≤2 := by
      have nd' : u.Nodup := nd.sublist List.filter_sublist
      apply nd'.length_le_of_subset (l₂:=[2^(w+1)+1,2^(w+1)-1])
      intro t ht
      obtain ⟨m,mx⟩ := nel t ht
      have b := h t m (by omega)
      rw [mx] at b
      simpa only [Binary,List.mem_cons,List.not_mem_nil,or_false] using b
    have small : (v.map f).sum≤w*(w+1) := by
      apply ih (nd.sublist List.filter_sublist)
      · intro t m
        have := rest t m
        have := a t this.1
        have := (rest t m).2
        omega
      exact fun t m => h t (rest t m).1
    have large := Nat.le_trans (charge_bound (w:=w+1) (f:=f)
      (l:=u) (fun t m => Nat.le_of_eq (nel t m).2)) (Nat.mul_le_mul_right _ last)
    rw [←sum_reorder (perm.map f),List.map_append,List.sum_append]
    have z : (w+1)*(w+1+1)=w*(w+1)+2*(w+1) := by
      rw [Nat.mul_succ,Nat.succ_mul w (w+1)]
      omega
    omega

def charge (w : Nat) (l : List Int) := (l.map (q w)).sum

theorem charge_cap (nd : l.Nodup) (w : Nat) : charge w l ≤ min (l.length*w) (w*(w+1)) :=
  Nat.le_min.mpr ⟨charge_bound (fun t _ => q_le w t),
    binary_budget nd (fun t _ => q_le w t) (fun _ _ => q_binary)⟩

#print axioms charge_cap
end Fixed.Two
