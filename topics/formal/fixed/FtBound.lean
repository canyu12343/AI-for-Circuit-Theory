import FtWired

namespace Fixed.Probes
open Four.Power Ratios

private theorem binary_cap {x : List Nat} {c : Nat} (l : x.length = 3)
    (h : ∀ j ∈ x, j ≤ c) : (binary x).natAbs < 2^(c+2) := by
  cases x with
  | nil => simp at l
  | cons a xs =>
    cases xs with
    | nil => simp at l
    | cons b ys =>
      cases ys with
      | nil => simp at l
      | cons e zs =>
        have z : zs=[] := List.length_eq_zero_iff.mp (by simpa [List.length_cons] using l)
        subst zs
        have p := Nat.pow_le_pow_right (n:=2) (by decide) (h a (by simp))
        have q := Nat.pow_le_pow_right (n:=2) (by decide) (h b (by simp))
        have r := Nat.pow_le_pow_right (n:=2) (by decide) (h e (by simp))
        have pos : 0 < (2:Nat)^c := Nat.pow_pos (by decide)
        simp only [binary_cons,binary_nil,Int.add_zero,Nat.pow_succ]
        have cast (k : Nat) : (2:Int)^k = (↑((2:Nat)^k):Int) := (Int.natCast_pow 2 k).symm
        rw [cast,cast,cast,←Int.natCast_add,←Int.natCast_add,Int.natAbs_natCast]
        omega

theorem small_of_bound {c : Nat} (bound : ∀ i j, j ∈ book.words i → j ≤ (c:Int)) :
    Small book (c+2) := by
  intro i
  have h := letter_spaced i
  obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  have lowCap := h.minimum j mj
  have high := bound i j mj
  refine ⟨low (book.words i),binary (lower (book.words i)),by omega,?_,?_,h.scaled⟩
  · have odd := h.odd
    have nonzero : binary (lower (book.words i))%2 ≠ 0 :=
      fun e => odd (Int.dvd_of_emod_eq_zero e)
    omega
  · apply binary_cap ((lower_length _).trans (book.len i))
    intro a m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    have := bound i t mt
    omega

theorem scale : Small book 12800000002 := by
  apply small_of_bound (c:=12800000000)
  intro i j m
  obtain ⟨k,h,_,n⟩ := table_index (c:=i) m
  have e : k ≤ 8 := by omega
  rw [←h]
  by_cases ex : k=8
  · rw [ex]; decide
  have p : 5*addr k ≤ addr 8 := sep (by omega)
  have z : addr 8 = 12800000000 := by decide
  omega

end Fixed.Probes
