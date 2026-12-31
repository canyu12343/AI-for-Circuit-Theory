import FgMarkov

namespace FanIn.Sample
noncomputable section
open Classical

def uncovered (q : Nat) (bad : Nat → Prop) (ys : List Nat) : Prop :=
  ∃ t ∈ List.range q, ∀ y ∈ ys, bad ((t+y)%q)

/-- For one fixed target, count every last list missing all good residues. -/
theorem miss_exact (q n t : Nat) (bad : Nat → Prop) :
    number (samples (List.range q) n) (fun ys => ∀ y ∈ ys, bad ((t+y)%q)) =
      number (List.range q) bad ^ n := by
  unfold number
  induction n with
  | zero => simp [samples, flag]
  | succ n ih =>
    rw [tot_samples]
    have step (ys : List Nat) :
        tot (List.range q) (fun u => flag (∀ y ∈ u::ys, bad ((t+y)%q))) =
          flag (∀ y ∈ ys, bad ((t+y)%q)) * tot (List.range q) (fun y => flag (bad y)) := by
      simp only [List.forall_mem_cons, flag_joint, tot_rmul]
      rw [Int.mul_comm]
      have cy := cyclic' q t (fun y => flag (bad y))
      rw [cy]
    simp only [step, tot_rmul, ih, Int.pow_succ]

theorem uncovered_bound (q n : Nat) (bad : Nat → Prop) :
    number (samples (List.range q) n) (uncovered q bad) ≤
      q * number (List.range q) bad ^ n := by
  have h := number_union (samples (List.range q) n) (List.range q)
    (fun ys t => ∀ y ∈ ys, bad ((t+y)%q))
  simp only [miss_exact, tot_const, List.length_range] at h
  exact h

/-- A single fixed last list works even for adaptive targets. -/
theorem cover_all {q n : Nat} {bad : Nat → Prop}
    (h : q * number (List.range q) bad ^ n < (q : Int)^n) :
    ∃ ys ∈ samples (List.range q) n, ∀ t < q, ∃ y ∈ ys, ¬bad ((t+y)%q) := by
  have hh := Int.lt_of_le_of_lt (uncovered_bound q n bad) h
  have hl : (q : Int)^n = ((samples (List.range q) n).length : Int) := by simp
  rw [hl] at hh
  obtain ⟨ys,hm,hn⟩ := exists_outside hh
  refine ⟨ys,hm,?_⟩
  intro t ht
  apply Classical.byContradiction
  intro he
  apply hn
  refine ⟨t,List.mem_range.mpr ht,?_⟩
  intro y hy
  exact Classical.byContradiction (fun hb => he ⟨y,hy,hb⟩)

end
end FanIn.Sample
