import FsCollect
import FsReplay

/-! An extension can keep the exact gate choices of any previously
fixed implementation of the old star chain. -/
namespace FanIn.Star
variable {g n x : Nat} {xs ys zs : List Nat} {old more : List (List Nat)}

theorem join_rows (a : interpret g xs old=some ys) (b : interpret g ys more=some zs) :
    interpret g xs (old++more)=some zs := by
  induction old generalizing xs with
  | nil =>
    rw [interpret] at a
    cases a
    exact b
  | cons row old ih =>
    rw [interpret] at a
    rw [List.cons_append,interpret]
    split at a
    · rename_i test
      rw [ite_eq_left test]
      exact ih a
    · contradiction

private theorem Path.resume (p : Path g (ys++xs)) :
    ∃ rows, interpret g xs rows=some (ys++xs) ∧ rows.length=ys.length := by
  induction ys with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons v ys ih =>
    rw [List.cons_append] at p ⊢
    obtain ⟨rows,run,len⟩ := ih p.last.1
    obtain ⟨row,lo,hi,old,eq⟩ := p.rule
    have ok : row.all (fun u => decide (u∈1::(ys++xs)))=true := by simpa using old
    have final : interpret g (ys++xs) [row] = some (v::(ys++xs)) := by
      rw [interpret,ite_eq_left ⟨lo,hi,ok⟩,interpret,eq]
    exact ⟨rows++[row],join_rows run final,by simp [len]⟩

theorem Path.program (p : Path g ys) :
    ∃ rows, interpret g [] rows=some ys ∧ rows.length=ys.length := by
  have h : Path g (ys++[]) := by simpa using p
  simpa using h.resume

theorem Made.splice (h : Made g xs ys x n) :
    ∃ rows, rows.length≤n ∧ interpret g xs rows=some ys ∧
    ∀ start prefixRows, interpret g start prefixRows=some xs →
      interpret g start (prefixRows++rows)=some ys := by
  obtain ⟨pre,eq⟩ := h.keep
  subst ys
  obtain ⟨rows,run,len⟩ := h.path.resume
  have cap := h.cost
  rw [List.length_append] at cap
  exact ⟨rows,by omega,run,fun _ _ past => join_rows past run⟩

end FanIn.Star
