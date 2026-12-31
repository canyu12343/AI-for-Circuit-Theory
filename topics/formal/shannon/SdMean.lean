import SdOdd

/-! Worst-case and first-moment inequalities for the full odd population. -/

namespace Shift.Depth

variable {D w S : Nat}

theorem sum_bound {xs : List Int} {f : Int → Nat} (ys : List Int) (distinct : ys.Nodup)
    (ok : ∀ x ∈ ys, x ∉ xs → D ≤ f x + 2) :
    D*ys.length ≤ (ys.map f).sum + 2*ys.length + D*xs.length := by
  have count : ∀ zs : List Int, (∀ x ∈ zs, x ∉ xs → D ≤ f x + 2) →
      D*zs.length ≤ (zs.map f).sum + 2*zs.length +
        D*(zs.filter (fun x => decide (x ∈ xs))).length := by
    intro zs
    induction zs with
    | nil => simp
    | cons x zs ih =>
      intro k
      have b := ih (fun y mem => k y (by simp [mem]))
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add D zs.length]
      by_cases p : x ∈ xs
      · simp only [List.filter_cons,p,decide_true,↓reduceIte,List.length_cons,Nat.mul_add,
          Nat.mul_one]
        omega
      have q := k x (by simp) p
      simp only [List.filter_cons,p,decide_false,Bool.false_eq_true,↓reduceIte,Nat.mul_one]
      omega
  exact Nat.le_trans (count ys ok)
    (Nat.add_le_add_left (Nat.mul_le_mul_left D (mark_bound ys xs distinct)) _)

theorem Benchmark.odd_exceptions (p : Benchmark w S D)
    (hw : 200 ≤ min w S) (hd : 2*D ≤ S) :
    ∃ xs : List Int, xs.length ≤ 2^(w-min w S/64) ∧
      ∀ x ∈ words w, x ∉ xs → ∀ t, Circuit S t x → D ≤ t+2 := by
  obtain ⟨xs,sz,all⟩ := p.exceptions hw hd
  refine ⟨xs,sz,?_⟩
  intro x mem out
  obtain ⟨lo,hi,_⟩ := (words_mem (w:=w) (by omega)).mp mem
  exact all x (Int.le_trans (Int.le_of_lt (p2pos _)) lo) hi out

/-- Quantitative mean bound, in integer units. The last term is the
explicit allowance for all exceptional inputs. The function f may be
any feasible depth schedule, in particular a pointwise minimum. -/
theorem Benchmark.first_moment (p : Benchmark w S D)
    (hw : 200 ≤ min w S) (hd : 2*D ≤ S) (f : Int → Nat)
    (realize : ∀ x, OddWord w x → Circuit S (f x) x) :
    D * 2^(w-2) ≤ ((words w).map f).sum + 2 * 2^(w-2) + D * 2^(w-min w S/64) := by
  obtain ⟨xs,sz,all⟩ := p.odd_exceptions hw hd
  have low := sum_bound (f:=f) (xs:=xs) (D:=D) (words w) (words_nodup _) (by
    intro x mem out
    exact all x mem out _ (realize x ((words_mem (by omega)).mp mem)))
  rw [words_length] at low
  exact Nat.le_trans low (Nat.add_le_add_left (Nat.mul_le_mul_left D sz) _)

/-- In particular the mean is strictly greater than D-3. -/
theorem Benchmark.mean (p : Benchmark w S D)
    (hw : 1024 ≤ min w S) (hd : 2*D ≤ S) (f : Int → Nat)
    (realize : ∀ x, OddWord w x → Circuit S (f x) x) :
    D * 2^(w-2) < ((words w).map f).sum + 3 * 2^(w-2) := by
  have h := p.first_moment (by omega) hd f realize
  have g := p.small_cost hw hd
  omega

theorem Benchmark.worst (p : Benchmark w S D)
    (hw : 1024 ≤ min w S) (hd : 2*D ≤ S) :
    ∃ x, OddWord w x ∧ ∀ t, Circuit S t x → D ≤ t+2 := by
  obtain ⟨xs,sz,all⟩ := p.odd_exceptions (by omega) hd
  have dp : 0 < D := by
    have h := p.1 0
    rw [tail_zero,Nat.zero_mul] at h
    by_cases e : D = 0
    · rw [e,Nat.pow_zero] at h
      omega
    omega
  have little : xs.length < (words w).length := by
    rw [words_length]
    have x := Nat.mul_le_mul_left D sz
    have g := p.small_cost hw hd
    have h := Nat.mul_le_mul_right xs.length dp
    rw [Nat.one_mul] at h
    omega
  apply Classical.byContradiction
  intro ne
  apply Nat.not_le_of_gt little
  apply List.Nodup.length_le_of_subset (words_nodup _)
  intro x mem
  apply Classical.byContradiction
  intro out
  exact ne ⟨x,(words_mem (by omega)).mp mem,all x mem out⟩

end Shift.Depth
