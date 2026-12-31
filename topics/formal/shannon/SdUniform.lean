import SdOuter

/-! Finite versions of the distributional depth lower theorem. -/

namespace Shift.Depth

variable {w S D : Nat}

/-- An exceptional list for all positive odd words of exactly w bits.
The bound holds in particular for S ≥ log₂ w once w and S are large.
It is uniform with no chosen leading ratio between w and S. -/
theorem Benchmark.uniform (p : Benchmark w S D)
    (big : 200 ≤ min w S) (span : w ≤ 2^(S-2)*S) :
    ∃ xs : List Int, xs.length ≤ 2^(w-min w S/64) ∧
      ∀ x : Int, OddWord w x → x ∉ xs → ∀ t, Circuit S t x → D ≤ t+2 := by
  by_cases small : 2*D ≤ S
  · obtain ⟨xs,sz,all⟩ := p.odd_exceptions big small
    exact ⟨xs,sz,fun x hw => all x ((words_mem (by omega)).mpr hw)⟩
  exact ⟨[],by simp,fun _ hw _ _ c => p.outer (by omega) span (by omega) hw.1 c⟩

theorem Benchmark.uniform_net (p : Benchmark w S D)
    (big : 200 ≤ min w S) (span : w ≤ 2^(S-2)*S) :
    ∃ xs : List Int, xs.length ≤ 2^(w-min w S/64) ∧
      ∀ x : Int, OddWord w x → x ∉ xs →
        ∀ (g : List Wire) (t : Nat), Net S g → Feed g t x → D ≤ t+2 := by
  obtain ⟨xs,sz,all⟩ := p.uniform big span
  exact ⟨xs,sz,fun x hw out _ t net f => all x hw out t (net.output f)⟩

theorem Benchmark.uniform_worst (p : Benchmark w S D)
    (big : 1024 ≤ min w S) (span : w ≤ 2^(S-2)*S) :
    ∃ x, OddWord w x ∧ ∀ t, Circuit S t x → D ≤ t+2 := by
  by_cases small : 2*D ≤ S
  · exact p.worst big small
  have witness : ∃ x, x ∈ words w := by
    apply List.exists_mem_of_ne_nil
    intro e
    have g := words_length w
    rw [e,List.length_nil] at g
    exact Nat.ne_of_gt (Nat.pow_pos (by decide)) g.symm
  obtain ⟨x,mem⟩ := witness
  have hw := (words_mem (by omega)).mp mem
  exact ⟨x,hw,fun _ c => p.outer (by omega) span (by omega) hw.1 c⟩

theorem Benchmark.uniform_mean (p : Benchmark w S D)
    (big : 1024 ≤ min w S) (span : w ≤ 2^(S-2)*S) (f : Int → Nat)
    (realize : ∀ x, OddWord w x → Circuit S (f x) x) :
    D * 2^(w-2) < ((words w).map f).sum + 3 * 2^(w-2) := by
  by_cases small : 2*D ≤ S
  · exact p.mean big small f realize
  have g := sum_bound (f:=f) (xs:=[]) (D:=D) (words w) (words_nodup _) (by
    intro x mem _
    have hw := (words_mem (by omega)).mp mem
    exact p.outer (by omega) span (by omega) hw.1 (realize x hw))
  rw [words_length,List.length_nil,Nat.mul_zero] at g
  have pos : 0 < 2^(w-2) := Nat.pow_pos (by decide)
  omega

theorem power_span (high : 4 ≤ S) (span : w ≤ 2^S) :
    w ≤ 2^(S-2)*S := by
  have e := Nat.pow_add 2 (S-2) 2
  rw [show S-2+2=S by omega] at e
  exact Nat.le_trans span (e.symm ▸ Nat.mul_le_mul_left _ high)

end Shift.Depth
