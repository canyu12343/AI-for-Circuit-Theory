import FsStep

namespace FanIn.Star
variable {g x v b : Nat} {xs : List Nat}

/-- Append b digits including any leading zeros. Each digit costs one
full step and at most one step adding at most g-1 copies of the unit. -/
theorem Path.digits (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (small : v<g^b) : ∃ ys, Made g xs ys (g^b*x+v) (2*b) := by
  induction b generalizing v with
  | zero =>
    have zero : v=0 := by simp at small; omega
    rw [zero,Nat.pow_zero,Nat.one_mul,Nat.add_zero]
    exact ⟨_,.same p atX _⟩
  | succ b ih =>
    have pos := show 0<g by omega
    have lower : v/g<g^b := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [←Nat.pow_succ])
    obtain ⟨mid,h⟩ := ih lower
    obtain ⟨next,f⟩ := h.path.full hg h.endpt
    obtain ⟨out,t⟩ := f.path.copies f.endpt (List.mem_cons_self ..) (Nat.mod_lt v pos)
    have eq : g*(g^b*x+v/g)+v%g*1=g^(b+1)*x+v := by
      rw [Nat.mul_one,Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,
        Nat.pow_succ,Nat.mul_assoc]
      ac_rfl
    rw [eq] at t
    exact ⟨out,((h.thenDo f).thenDo t).budget (by omega)⟩

/-- Optional high carry before the b ordinary digits. -/
theorem Path.high (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (small : v<2*g^b) : ∃ ys, Made g xs ys (g^b*x+v) (2*b+1) := by
  have pos : 0<g^b := Nat.pow_pos (by omega)
  have hi : v/g^b<g := Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul pos).2 small) hg
  obtain ⟨mid,h⟩ := p.copies atX (List.mem_cons_self ..) hi
  rw [Nat.mul_one] at h
  obtain ⟨out,f⟩ := h.path.digits hg h.endpt (Nat.mod_lt v pos)
  rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod] at f
  exact ⟨out,(h.thenDo f).budget (by omega)⟩

/-- Search for the least positive exponent reaching an integer. The
fuel is a search bound. Only the computed width enters the cost. -/
private def search (g n : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => if n≤g^(b+1) then search g n b else b+2

def width (g n : Nat) := search g n n

private theorem search_spec {n : Nat} (hg : 2≤g) (bound : n≤g^(b+1)) :
    1≤search g n b ∧ n≤g^(search g n b) ∧
    ∀ k, 1≤k → n≤g^k → search g n b≤k := by
  induction b with
  | zero => exact ⟨Nat.le_refl _,bound,fun _ h _ => h⟩
  | succ b ih =>
    rw [search]
    split
    · rename_i eq
      exact ih eq
    · rename_i large
      refine ⟨by omega,bound,?_⟩
      intro k _ hi
      have := (Nat.pow_lt_pow_iff_right (show 1<g by omega)).1
        (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge large) hi)
      omega

theorem width_spec (hg : 2≤g) (n : Nat) :
    1≤width g n ∧ n≤g^width g n ∧ ∀ k, 1≤k → n≤g^k → width g n≤k := by
  have h : n<g^n := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hg _)
  exact search_spec hg (Nat.le_trans (Nat.le_of_lt h)
    (Nat.pow_le_pow_right (by omega : 0<g) (Nat.le_succ n)))

end FanIn.Star
