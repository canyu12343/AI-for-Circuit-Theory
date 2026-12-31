import SuEntry
import SuDepthWeight

/-!
Weighted variant of digit pairing. In contrast with the cost-only
compiler, timing uses a second invariant asserting that the sum of the
ordinary binary weights of all digit occurrences equals the weight of
the target. It cannot be inferred from an equality of integer sums alone.
-/
namespace Shift.Positive

def Entry.mass (e : Entry) : Nat :=
  if e.tag=0 then wt e.digit else 2*wt e.digit

private theorem prepend {b L i n u t : Nat} {l : List Entry}
    (h : Packed b L (i+1) n l)
    (dig : 0<u ∧ u<2^b) (ht : t<L)
    (fresh : t=0 → (i/L,u) ∉ keys L l)
    (budget : t≠0 → 2*l.length+1 ≤ n+(keys L l).length) :
    Packed b L i (n+1) (⟨i,u,t⟩::l) := by
  refine ⟨?_,?_,List.nodup_cons.mpr ⟨?_,h.distinct⟩,?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl|hl
    · exact dig
    · exact h.digits _ hl
  · intro e he
    rcases List.mem_cons.mp he with rfl|hl
    · exact ⟨Nat.le_refl _,by dsimp; omega,ht⟩
    · exact h.skip.loc _ hl
  · intro hi
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hi
    have := h.loc e he
    dsimp only at eq
    omega
  · by_cases tz : t=0
    · simp only [keys,tz,ite_true]
      exact List.nodup_cons.mpr ⟨fresh tz,h.fresh⟩
    · simp only [keys,tz,ite_false]
      exact h.fresh
  · have := h.count
    by_cases tz : t=0
    · simp only [keys,tz,ite_true,List.length_cons]; omega
    · have := budget tz
      simp only [keys,tz,ite_false,List.length_cons]; omega

private theorem extract_item {b L i n : Nat} {l r : List Entry} {e : Entry}
    (h : Packed b L i n (l ++ e :: r)) (ht : e.tag=0) :
    Packed b L i n (l++r) ∧ 2*(l++r).length+1 ≤ n+(keys L (l++r)).length := by
  have sub : (l ++ r).Sublist (l ++ e :: r) :=
    (List.Sublist.refl l).append ((List.Sublist.refl r).cons e)
  have sub' : (keys L (l ++ r)).Sublist (keys L (l ++ e :: r)) := by
    rw [keys_append,keys_append,keys,ite_eq_left ht]
    exact (List.Sublist.refl _).append ((List.Sublist.refl _).cons _)
  have count : 2*(l++r).length+1 ≤ n+(keys L (l++r)).length := by
    have cnt := h.count
    simp only [keys_append,keys,ht,ite_true,List.length_append,List.length_cons] at cnt ⊢
    omega
  exact ⟨⟨fun z hz => h.digits _ (sub.subset hz),fun z hz => h.loc _ (sub.subset hz),
    h.distinct.sublist (sub.map Entry.pos),h.fresh.sublist sub',by omega⟩,count⟩

theorem weighted_pairs {L b : Nat} (hL : 0 < L) (i n x : Nat)
    (limit : x < 2^(b*n)) :
    ∃ l, Packed b L i n l ∧ total (Entry.value b) l = 2^(b*i)*x ∧
      total Entry.mass l = wt x := by
  induction n generalizing i x with
  | zero =>
    simp only [Nat.mul_zero,Nat.pow_zero] at limit
    have ex : x = 0 := by omega
    exact ⟨[], ⟨by simp [Digits],by simp,by simp,by simp [keys],by simp⟩,
      by simp [ex],by simp [ex]⟩
  | succ n ih =>
    have pos : 0 < 2^b := Nat.pow_pos (by decide)
    have div : x/2^b < 2^(b*n) := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [Nat.mul_succ,Nat.pow_add] at limit
      exact limit
    obtain ⟨l,pack,eq,cnt⟩ := ih (i+1) (x/2^b) div
    let u := x % 2^b
    have hu : u < 2^b := Nat.mod_lt _ pos
    have val : 2^(b*i)*u + total (Entry.value b) l = 2^(b*i)*x := by
      rw [eq,Nat.mul_succ b i,Nat.pow_add,Nat.mul_assoc,← Nat.mul_add]
      exact congrArg (2^(b*i) * ·) (Nat.mod_add_div x (2^b))
    have mass : wt u + total Entry.mass l = wt x := by rw [cnt]; exact (wt_cut x b).symm
    by_cases zero : u = 0
    · simp only [zero, Nat.mul_zero, wt_zero, Nat.zero_add] at val mass
      exact ⟨l,pack.skip,val,mass⟩
    have dig := And.intro (Nat.pos_of_ne_zero zero) hu
    by_cases mem : (i/L,u) ∈ keys L l
    · obtain ⟨e,he,ht,h⟩ := keys_mem.mp mem
      obtain ⟨hz, hd⟩ := Prod.mk.inj h
      have hh := pack.loc e he
      obtain ⟨l₁,l₂,hl⟩ := List.mem_iff_append.mp he
      subst l
      obtain ⟨pk,budget⟩ := extract_item pack ht
      have lt : e.pos-i < L := by
        have lo := Nat.div_mul_le_self i L
        have hi := Nat.mod_add_div e.pos L
        rw [hz, Nat.mul_comm L] at hi
        have := Nat.mod_lt e.pos hL
        omega
      have ne : e.pos-i≠0 := by omega
      refine ⟨⟨i,u,e.pos-i⟩::(l₁++l₂), prepend pk dig lt (fun t => False.elim (ne t))
        (fun _ => budget),?_,?_⟩
      · have ex : 2^(b*(e.pos-i)) * (2^(b*i) * u) = 2^(b*e.pos)*u := by
          rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        simp only [total_append,total_cons,Entry.value,Entry.low,repeatAt,ht,hd,ne,ite_true,ite_false,ex] at val ⊢
        omega
      · simp only [total_append,total_cons,Entry.mass,ht,hd,ne,ite_true,ite_false] at mass ⊢
        omega
    · exact ⟨⟨i,u,0⟩::l, prepend pack dig hL (fun _ => mem) (by simp),
        by rw [total_cons]; exact val,by rw [total_cons]; exact mass⟩

end Shift.Positive
