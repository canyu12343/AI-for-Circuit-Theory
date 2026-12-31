import SuEntry

/-!
Pairing is proved by induction on the number of remaining digits.
The induction proceeds on the suffix above the current digit. Its list
of unmatched keys contains at most one slot for each window and digit.
-/
namespace Shift.Positive

private theorem starts_before {b L i n : Nat} {l : List Entry}
    (h : Packed b L (i+1) n l) : i ∉ l.map Entry.pos := by
  intro mem
  obtain ⟨e,he,ee⟩ := List.mem_map.mp mem
  have := h.loc e he
  omega

private theorem unpaired {b L i n u : Nat} {l : List Entry}
    (h : Packed b L (i+1) n l) (hL : 0 < L) (hu : 0 < u) (hb : u < 2^b)
    (free : (i/L,u) ∉ keys L l) :
    Packed b L i (n+1) (⟨i,u,0⟩ :: l) := by
  refine ⟨?_, ?_, List.nodup_cons.mpr ⟨starts_before h, h.distinct⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hl
    · exact ⟨hu,hb⟩
    · exact h.digits _ hl
  · intro e he
    rcases List.mem_cons.mp he with rfl | hl
    · exact ⟨Nat.le_refl _, by dsimp; omega, hL⟩
    · exact h.skip.loc _ hl
  · exact List.nodup_cons.mpr ⟨free,h.fresh⟩
  · have := h.count
    simp only [keys, ite_true, List.length_cons]
    omega

private theorem distance {i j L : Nat} (hL : 0 < L) (same : j/L=i/L) : j-i < L := by
  have lo := Nat.div_mul_le_self i L
  have hi := Nat.mod_add_div j L
  rw [same, Nat.mul_comm L] at hi
  have := Nat.mod_lt j hL
  omega

private theorem make_pair {b L i n u : Nat} {l r : List Entry} {e : Entry}
    (h : Packed b L (i+1) n (l ++ e :: r))
    (hL : 0 < L) (hu : 0 < u) (hb : u < 2^b)
    (ht : e.tag = 0) (hz : e.pos/L = i/L) :
    Packed b L i (n+1) (⟨i,u,e.pos-i⟩ :: (l ++ r)) := by
  have bound := h.loc e (by simp)
  have ne : e.pos-i ≠ 0 := by omega
  have sub : (l ++ r).Sublist (l ++ e :: r) :=
    (List.Sublist.refl l).append ((List.Sublist.refl r).cons e)
  have sub' : (keys L (l ++ r)).Sublist (keys L (l ++ e :: r)) := by
    rw [keys_append,keys_append,keys, ite_eq_left ht]
    exact (List.Sublist.refl _).append ((List.Sublist.refl _).cons _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hl
    · exact ⟨hu,hb⟩
    · exact h.digits _ (sub.subset hl)
  · intro z hz'
    rcases List.mem_cons.mp hz' with rfl | hl
    · exact ⟨Nat.le_refl _, by dsimp; omega, distance hL hz⟩
    · exact h.skip.loc _ (sub.subset hl)
  · refine List.nodup_cons.mpr ⟨?_,h.distinct.sublist (sub.map Entry.pos)⟩
    exact fun hi => starts_before h ((sub.map Entry.pos).subset hi)
  · simp only [keys, ne, ite_false]
    exact h.fresh.sublist sub'
  · have cnt := h.count
    simp only [keys_append,keys,ht,ne, ite_true, ite_false,List.length_append,List.length_cons] at cnt ⊢
    omega

private theorem pair_value {b i : Nat} {e : Entry} (l r : List Entry)
    (hi : i < e.pos) (ht : e.tag = 0) :
    total (Entry.value b) (⟨i,e.digit,e.pos-i⟩ :: (l ++ r)) =
    2^(b*i)*e.digit + total (Entry.value b) (l ++ e :: r) := by
  have ne : e.pos-i ≠ 0 := by omega
  have ex : 2^(b*(e.pos-i)) * (2^(b*i) * e.digit) = 2^(b*e.pos)*e.digit := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
  simp only [total_append,total_cons,Entry.value,Entry.low,repeatAt,ht,ne,ite_true,ite_false,ex]
  omega

theorem pair_digits {L b : Nat} (hL : 0 < L) (i n x : Nat)
    (limit : x < 2^(b*n)) :
    ∃ l, Packed b L i n l ∧ total (Entry.value b) l = 2^(b*i)*x := by
  induction n generalizing i x with
  | zero =>
    simp only [Nat.mul_zero,Nat.pow_zero] at limit
    have ex : x = 0 := by omega
    exact ⟨[], ⟨by simp [Digits],by simp,by simp,by simp [keys],by simp⟩, by simp [ex]⟩
  | succ n ih =>
    have pos : 0 < 2^b := Nat.pow_pos (by decide)
    have div : x/2^b < 2^(b*n) := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [Nat.mul_succ,Nat.pow_add] at limit
      exact limit
    obtain ⟨l, pack, eq⟩ := ih (i+1) (x/2^b) div
    let u := x % 2^b
    have hu : u < 2^b := Nat.mod_lt _ pos
    have splitEq : 2^(b*i)*u + total (Entry.value b) l = 2^(b*i)*x := by
      rw [eq,Nat.mul_succ b i,Nat.pow_add,Nat.mul_assoc,← Nat.mul_add]
      exact congrArg (2^(b*i) * ·) (Nat.mod_add_div x (2^b))
    by_cases zero : u = 0
    · exact ⟨l,pack.skip,by simpa only [zero,Nat.mul_zero,Nat.zero_add] using splitEq⟩
    have pu := Nat.pos_of_ne_zero zero
    by_cases mem : (i/L,u) ∈ keys L l
    · obtain ⟨e,he,ht,h⟩ := keys_mem.mp mem
      obtain ⟨hz, hd⟩ := Prod.mk.inj h
      have hh := pack.loc e he
      obtain ⟨l₁,l₂,hl⟩ := List.mem_iff_append.mp he
      subst l
      refine ⟨⟨i,u,e.pos-i⟩ :: (l₁ ++ l₂), make_pair pack hL pu hu ht hz, ?_⟩
      rw [← hd, pair_value _ _ (by omega) ht, hd]
      exact splitEq
    · refine ⟨⟨i,u,0⟩ :: l, unpaired pack hL pu hu mem, ?_⟩
      rw [total_cons]
      exact splitEq

end Shift.Positive
