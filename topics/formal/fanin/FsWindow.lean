import FsNear

/-!
Joint sharp threshold in digit width, additive distance and number of
new star steps. Failure, when present, already occurs at exactly the
first distance excluded by the uniform greedy bound.
-/
namespace FanIn.Star
variable {g r n V : Nat}

/-- Same width with a distance cap. -/
def WidthDistance (g r n V : Nat) : Prop :=
  ∀ (xs : List Nat) z, Path g xs → g^(r-1)≤xs.headD 1 → xs.headD 1≤z → z<g^r →
    z-xs.headD 1≤V → ∃ out, Made g xs out z n

/-- The broader near-prefix promise with the same distance cap. -/
def NearDistance (g r n V : Nat) : Prop :=
  ∀ (xs : List Nat) z, Path g xs → xs.headD 1≤z → z<g*xs.headD 1 → z<g^r →
    z-xs.headD 1≤V → ∃ out, Made g xs out z n

theorem NearDistance.to_width (h : NearDistance g r n V) (hg : 2≤g) :
    WidthDistance g r n V := by
  intro xs z p base lo hi diff
  have lower := Nat.mul_le_mul_left g base
  rw [Nat.mul_comm g,←Nat.pow_succ] at lower
  have le := Nat.pow_le_pow_right (n:=g) (by omega)
    (show r≤(r-1).succ by omega)
  exact h xs z p lo (by omega) hi diff

theorem WidthDistance.necessary (budget : WidthDistance g r n V) (hg : 2≤g) :
    nearCost g r≤n ∨ V+1<2*g^n := by
  by_cases small : V+1<2*g^n
  · exact .inr small
  apply Or.inl
  apply Critical.lower _ hg
  intro xs z path base lo hi eq
  exact budget _ _ path base lo hi (by omega)

theorem joint_near (hg : 2≤g) :
    NearDistance g r n V ↔ nearCost g r≤n ∨ V+1<2*g^n := by
  constructor
  · exact fun budget => (budget.to_width hg).necessary hg
  · intro test xs z p lo close hi diff
    rcases test with wide|narrow
    · exact (exact_near hg).2 wide xs z p lo close hi
    obtain ⟨out,f⟩ := p.advance (v:=z-xs.headD 1) (n:=n) hg (by omega) (by omega)
    rw [Nat.add_sub_of_le lo] at f
    exact ⟨out,f⟩

theorem joint_width (hg : 2≤g) :
    WidthDistance g r n V ↔ nearCost g r≤n ∨ V+1<2*g^n :=
  ⟨fun budget => budget.necessary hg,fun test => ((joint_near hg).2 test).to_width hg⟩

theorem first_failure (hg : 2≤g) (small : n<nearCost g r) :
    ∃ xs : List Nat, Path g xs ∧ g^(r-1)≤xs.headD 1 ∧ xs.headD 1+(2*g^n-1)<g^r ∧
      ¬∃ out, Made g xs out (xs.headD 1+(2*g^n-1)) n := by
  apply Classical.byContradiction
  intro impossible
  have test : Critical g r n := by
    intro xs z p base _ hi eq
    subst z
    exact Classical.byContradiction (fun bad => impossible ⟨xs,p,base,hi,bad⟩)
  exact Nat.not_le_of_gt small (test.lower hg)

end FanIn.Star
