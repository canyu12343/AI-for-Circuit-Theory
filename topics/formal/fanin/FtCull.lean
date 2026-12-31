import FtReview

/-! Deadline restriction and tight subcircuits for equality in a shell. -/
namespace FanIn.Tail
variable {g d n x y : Nat} {net : Graph}

/-- Keep all earlier times, and other values at the designated time. -/
theorem cut (c : Circuit g net) (h : Ready net (d+1) x)
    (fresh : ¬ Ready net d x) :
    ∃ sub : Graph, Circuit g sub ∧ sub.length < net.length ∧
    (∀ v, Ready net d v → Ready sub d v) ∧
    (∀ v, v≠x → Ready net (d+1) v → Ready sub (d+1) v) := by
  let keep := fun v : Gate => decide (v.time < d+1 ∨ (v.time=d+1 ∧ v.value≠x))
  have carry (i y : Nat) (le : i ≤ d) (hy : Ready net i y) : Ready (net.filter keep) i y := by
    rcases hy with e|⟨z,hz,e,t⟩
    · exact .inl e
    · exact .inr ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true
        (Or.inl (by omega))⟩,e,t⟩
  refine ⟨net.filter keep,?_,?_,fun v => carry d v (Nat.le_refl _),?_⟩
  · intro v hv
    obtain ⟨orig,k⟩ := List.mem_filter.mp hv
    have := of_decide_eq_true k
    obtain ⟨pos,lo,hi,val,old⟩ := c _ orig
    exact ⟨pos,lo,hi,val,fun a ha => carry _ a (by omega) (old _ ha)⟩
  · rcases h with e|⟨z,hz,e,t⟩
    · exact False.elim (fresh (.inl e))
    have atTop : z.time=d+1 := by
      apply Nat.le_antisymm t
      apply Nat.le_of_not_lt
      intro low
      have rd : Ready net d x := .inr ⟨z,hz,e,by omega⟩
      exact fresh rd
    have bound := List.length_filter_le keep net
    rcases Nat.eq_or_lt_of_le bound with same|short
    · have bad := List.length_filter_eq_length_iff.mp same z hz
      simp [keep,atTop,e] at bad
    · exact short
  · intro v ne hv
    rcases hv with e|⟨z,hz,e,t⟩
    · exact .inl e
    · refine .inr ⟨z,List.mem_filter.mpr ⟨hz,?_⟩,e,t⟩
      dsimp only [keep]
      apply decide_eq_true
      omega

theorem cull (hg : 2≤g) (c : Circuit g net) (h : Ready net (d+1) x)
    (high : g^d < x) :
    ∃ sub : Graph, Circuit g sub ∧ sub.length < net.length ∧
    (∀ v, Ready net d v → Ready sub d v) ∧
    (∀ v, v≠x → Ready net (d+1) v → Ready sub (d+1) v) :=
  cut c h (fun z => Nat.not_le_of_gt high (z.capacity hg c))

theorem earlier (hg : 2≤g) (c : Circuit g net) (h : Ready net (d+1) x)
    (nd : n≤d) (near : g^(d+1)<x+g^n) (short : x<g^(d+1))
    (budget : net.length≤2*(d+1)-1-n)
    (v : Ready net (d+1) y) (ne : y≠x) : Ready net d y := by
  apply Classical.byContradiction
  intro fresh
  obtain ⟨sub,cs,less,_,keep⟩ := cut c v fresh
  have pw := Nat.mul_le_mul_right (g^n) (show 1≤g-1 by omega)
  rw [Nat.one_mul] at pw
  have lower := (band_cost hg cs (keep x (Ne.symm ne) h)
    (show n<d+1 by omega) (by omega) short).2
  omega

/-- No distinct value strictly above the previous capacity can also
appear at the top level when the threshold consumes the entire budget. -/
theorem exclusive (hg : 2≤g) (c : Circuit g net) (h : Ready net (d+1) x)
    (nd : n≤d) (near : g^(d+1)<x+g^n) (short : x<g^(d+1))
    (budget : net.length≤2*(d+1)-1-n)
    (v : Ready net (d+1) y) (high : g^d<y) : y=x := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_le_of_gt high ((earlier hg c h nd near short budget v ne).capacity hg c)

theorem Ready.positive (h : Ready net d x) (c : Circuit g net) : 0 < x := by
  induction d generalizing x with
  | zero =>
    rcases h with e|⟨v,hv,_,t⟩
    · omega
    · have := (c _ hv).1; omega
  | succ d ih =>
    by_cases ex : x=1
    · omega
    obtain ⟨l,lo,_,sum,old⟩ := h.parents c ex
    cases l with
    | nil => simp at lo
    | cons a l =>
      have p := ih (old a (by simp))
      rw [List.sum_cons] at sum
      omega

private theorem foreign_val (hg : 2≤g) (c : Circuit g net)
    (full : Ready net d (g^d)) (ov : x∈outputs net) (pos : 1<x) (lt : x<g^d)
    (np : ∀ a<d, x≠g^a) : Counted net (g^d) (d+1) := by
  induction d with
  | zero => simp at lt; omega
  | succ d ih =>
    have f := full_parent hg c full
    have p := Nat.lt_of_le_of_lt (power_ge_one hg d) (power_step hg d)
    rcases Nat.lt_trichotomy x (g^d) with low|equal|high
    · have small := ih f low (fun a ha => np a (by omega))
      exact small.push (power_step hg d) p (full.paid p)
    · exact False.elim (np d (by omega) equal)
    · exact ((saturated hg c f).push high pos ov).push lt p (full.paid p)

theorem full_only (hg : 2≤g) (c : Circuit g net) (full : Ready net d (g^d))
    (budget : net.length ≤ d) (h : Ready net d x) (low : x<g^d) :
    ∃ a<d, x=g^a := by
  have hp := h.positive c
  by_cases e : x=1
  · have : 0<d := by
      cases d with
      | zero => simp at low; omega
      | succ => omega
    exact ⟨0,this,by simp [e]⟩
  apply Classical.byContradiction
  intro bad
  have w := foreign_val hg c full (h.paid (by omega)) (by omega)
    low (fun a ha e => bad ⟨a,ha,e⟩)
  have := w.cost
  omega

end FanIn.Tail
