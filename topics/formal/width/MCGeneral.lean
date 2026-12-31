import MCFrame

/- An unconditional safe width, parameterized by extra nodes.
   All modules in this proof use only the Lean standard library. -/
namespace Safe.Dyad
open Gap Safe.Block
variable {w h k n : Nat} {l T : List Int}

theorem represent (hw : 1≤w) (fit : Fits w T) (c : Circuit l)
    (budget : (Extra T l).length≤k) : Model w k (Extra T l).length T l := by
  induction c with
  | root => exact start hw k T
  | @push a b z l _ ha hb g p o ih =>
    by_cases isTarget : z∈T
    · have e : Extra T (z::l)=Extra T l := by simp [Extra,isTarget]
      rw [e] at budget ⊢
      exact goal_step (ih budget) budget ha hb g p o (fit z isTarget)
    have e : Extra T (z::l)=z::Extra T l := by simp [Extra,isTarget]
    rw [e,List.length_cons] at budget ⊢
    exact extra_step (ih (by omega)) budget ha hb g o isTarget

theorem box_mono (le : h≤k) (D : Nat) : boxBound h D≤boxBound k D := by
  by_cases zero : k=0
  · have := Nat.eq_zero_of_le_zero (show h≤0 by omega)
    rw [this,zero];exact Nat.le_refl _
  have a := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) (h-1)
  have b := Nat.pow_le_pow_right (n:=2*k) (by omega) (show h-1≤k-1 by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ le) (Nat.le_trans a b)

theorem replay (hw : 1≤w) (fit : Fits w T) (c : Circuit l) (out : Outputs T l)
    (budget : (Extra T l).length≤k) :
    ∃ m, Circuit m ∧ Outputs T m ∧ Fits (width w k) m ∧ m.length≤l.length := by
  obtain ⟨x,A,_,policy⟩ := represent hw fit c budget
  let h := (Extra T l).length
  obtain ⟨y,sm,bl⟩ := small (List.range h) (w+k) x
  rw [List.length_range] at bl
  have bd : Limited h (shiftSize w k) y :=
    fun i hi => Nat.le_trans (bl i (List.mem_range.mpr hi)) (box_mono budget _)
  obtain ⟨m,r⟩ := policy y sm bd
  exact ⟨m,r.graph,fun a ha => r.done a ha (out a ha),r.fit,r.length⟩

/-- One common cap covers every budget n up to the size of the target list
plus k. Values are normalized positive odd coefficients, not shifted inputs.
Repeated parents and repeated labels are allowed. -/
theorem finite_iff (w k n : Nat) (T : List Int) (hw : 1≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T) (budget : n≤T.length+k) :
    (∃ l, Circuit l ∧ Outputs T l ∧ Fits (width w k) l ∧ l.length≤n) ↔
    (∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n) := by
  constructor
  · rintro ⟨l,c,out,_,le⟩
    exact ⟨l,c,out,le⟩
  rintro ⟨l,c,out,le⟩
  have := count_extra nd no1 out
  obtain ⟨m,cm,om,bm,lm⟩ := replay hw fit c out (by omega : (Extra T l).length≤k)
  exact ⟨m,cm,om,bm,by omega⟩

/-- If an incumbent uses at most |T|+k gates, a global optimum within
that cap exists. Its cost is minimal against all unbounded programs. -/
theorem optimum_in_cap (w k : Nat) (T : List Int) (hw : 1≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T)
    (incumbent : ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤T.length+k) :
    ∃ l, Circuit l ∧ Outputs T l ∧ Fits (width w k) l ∧
      ∀ m, Circuit m → Outputs T m → l.length≤m.length := by
  suffices h : ∀ n, n≤T.length+k → (∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n) →
      ∃ l, Circuit l ∧ Outputs T l ∧ Fits (width w k) l ∧
        ∀ m, Circuit m → Outputs T m → l.length≤m.length from
    h (T.length+k) (Nat.le_refl _) incumbent
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro le witness
    by_cases shorter : ∃ m, Circuit m ∧ Outputs T m ∧ m.length<n
    · obtain ⟨m,c,o,lm⟩ := shorter
      exact ih m.length lm (by omega) ⟨m,c,o,Nat.le_refl _⟩
    obtain ⟨l,c,o,b,ll⟩ := (finite_iff w k n T hw nd no1 fit le).mpr witness
    refine ⟨l,c,o,b,?_⟩
    intro m cm om
    have ge : ¬m.length<n := fun lt => shorter ⟨m,cm,om,lt⟩
    omega

#print axioms replay
#print axioms finite_iff
#print axioms optimum_in_cap
end Safe.Dyad
