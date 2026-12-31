import FsSharp

/-! Exact worst additional cost when the new target Z lies in
[Y,gY) and below g^r. These are precisely the prefix inequalities
used in the bridge. Every old chain must be retained unchanged. -/
namespace FanIn.Star
variable {g r n : Nat}

def NearBudget (g r n : Nat) : Prop :=
  ∀ (xs : List Nat) z, Path g xs → xs.headD 1≤z → z<g*xs.headD 1 → z<g^r →
    ∃ out, Made g xs out z n

/-- Even when both endpoints are required to have exactly r digits
(for r positive), the worst case is unchanged. -/
def WidthBudget (g r n : Nat) : Prop :=
  ∀ (xs : List Nat) z, Path g xs → g^(r-1)≤xs.headD 1 → xs.headD 1≤z → z<g^r →
    ∃ out, Made g xs out z n

theorem NearBudget.to_width (h : NearBudget g r n) (hg : 2≤g) : WidthBudget g r n := by
  intro xs z p base lo hi
  have lower := Nat.mul_le_mul_left g base
  rw [Nat.mul_comm g,←Nat.pow_succ] at lower
  have le := Nat.pow_le_pow_right (n:=g) (by omega)
    (show r≤(r-1).succ by omega)
  exact h xs z p lo (by omega) hi

def nearCost (g r : Nat) :=
  if g=2 ∨ (g=3 ∧ 3≤r) then r-1 else r

/-- Uniform success at the single critical distance in an r-digit
window. Failing this test is enough to rule out the whole budget. -/
def Critical (g r n : Nat) : Prop :=
  ∀ (xs : List Nat) z, Path g xs → g^(r-1)≤xs.headD 1 → xs.headD 1≤z → z<g^r →
    z=xs.headD 1+(2*g^n-1) → ∃ out, Made g xs out z n

private theorem Critical.basic (h : Critical g r n) (hg : 2≤g) : r-1≤n := by
  apply Nat.le_of_not_gt
  intro bad
  have pos : 0<g^n := Nat.pow_pos (by omega)
  have low := Nat.mul_le_mul_right (g^n) hg
  have room := Nat.pow_le_pow_right (n:=g) (by omega) (show n+1≤r-1 from bad)
  rw [Nat.pow_succ,Nat.mul_comm (g^n)] at room
  have high := Nat.mul_le_mul_right (g^(r-1)) hg
  have cap : g*(g^(r-1))=g^r := by
    rw [Nat.mul_comm,←Nat.pow_succ,show (r-1).succ=r by omega]
  obtain ⟨out,f⟩ := h (powers g (r-1)) (g^(r-1)+(2*g^n-1)) (powers_path hg _)
    (by rw [powers_tip]; exact Nat.le_refl _) (by rw [powers_tip];omega) (by omega)
    (by rw [powers_tip])
  have base : Simple g (powers g (r-1)) := fun _ mem _ => powers_all _ _ _ mem
  exact obstruction hg base f (by rw [powers_tip];omega) (by rw [powers_tip])

def doubled (g n : Nat) := 2*g^n :: powers g n

private theorem doubled_path (hg : 2≤g) (n : Nat) : Path g (doubled g n) := by
  have old : ∀ u∈[g^n], u∈1::powers g n := by
    intro u hu
    have e : u=g^n := by simpa using hu
    rw [e,←powers_tip]
    exact current _
  have p := (powers_path hg n).step _ (by simp) (by simp;omega) old
  rw [powers_tip,List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.two_mul] at p
  exact p

private theorem doubled_base (g i : Nat) : Simple g (doubled g i) := by
  intro v hv low
  change v<2*g^i at low
  change v∈1::(2*g^i)::powers g i at hv
  simp only [List.mem_cons] at hv
  apply powers_all g i
  simp only [List.mem_cons]
  rcases hv with unit|same|old
  · exact .inl unit
  · omega
  · exact .inr old

private theorem Critical.wide (h : Critical g r n) (hg : 4≤g) : r≤n := by
  apply Nat.le_of_not_gt
  intro bad
  have nval : n=r-1 := by have := h.basic (by omega);omega
  let j := r-1
  have pos : 0<g^j := Nat.pow_pos (by omega)
  have high := Nat.mul_le_mul_right (g^j) hg
  rw [Nat.mul_comm g,←Nat.pow_succ,show j.succ=r by unfold j;omega] at high
  have same : (doubled g j).headD 1=2*g^j := rfl
  have close : 4*g^j-1<2*(doubled g j).headD 1 := by rw [same];omega
  obtain ⟨out,step⟩ := h (doubled g j) (4*g^j-1) (doubled_path (by omega) _)
    (by rw [same];change g^j≤2*g^j;omega) (by rw [same];omega) (by omega)
    (by rw [same,nval]; change 4*g^j-1=2*g^j+(2*g^j-1);omega)
  exact obstruction (n:=j) (by omega) (doubled_base _ _) (step.budget (by unfold j;omega))
    close (by rw [same];omega)

private theorem no_eight : ¬Path 3 [8,3] := by
  intro h
  obtain ⟨rest,lo,hi,mem,eq⟩ := h.rule
  have size : rest.length=1 ∨ rest.length=2 := by omega
  rw [List.headD_cons] at eq
  have value : rest.sum=5 := by omega
  cases rest with
  | nil => simp at size
  | cons x xs =>
    have hx := mem x (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    cases xs with
    | nil => simp at value; omega
    | cons y ys =>
      have hy := mem y (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      have zero := List.eq_nil_of_length_eq_zero (show ys.length=0 by
        simp only [List.length_cons] at size;omega)
      subst ys
      simp only [List.sum_cons,List.sum_nil] at value
      omega

private theorem Critical.three (h : Critical 3 r n) (small : r≤2) : r≤n := by
  apply Nat.le_of_not_gt
  intro bad
  rcases show r=1 ∨ r=2 by omega with eq|eq
  · subst r
    obtain ⟨out,f⟩ := h [] 2 .unit (by decide) (by decide) (by decide)
      (by rw [show n=0 by omega]; decide)
    have size := f.cost
    have same := f.endpt
    have emp : out=[] := List.eq_nil_of_length_eq_zero (by simp at size;omega)
    subst out
    contradiction
  · subst r
    have start : Path 3 [3] := powers_path (g:=3) (by decide) 1
    obtain ⟨out,f⟩ := h [3] 8 start (by decide) (by decide) (by decide)
      (by rw [show n=1 by have := h.basic (by decide);omega]; decide)
    obtain ⟨pre,eq⟩ := f.keep
    subst out
    have size := f.cost
    rw [List.length_append] at size
    have same := f.endpt
    cases pre with
    | nil => contradiction
    | cons z zs =>
      rw [List.cons_append,List.headD_cons] at same
      subst z
      rw [List.length_cons] at size
      have emp : zs=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst zs
      exact no_eight f.path

theorem Critical.lower (h : Critical g r n) (hg : 2≤g) : nearCost g r≤n := by
    unfold nearCost
    split
    · exact h.basic hg
    · rename_i other
      by_cases tern : g=3
      · subst g
        exact h.three (by omega)
      · exact h.wide (by omega)


theorem WidthBudget.lower (h : WidthBudget g r n) (hg : 2≤g) : nearCost g r≤n :=
  Critical.lower (fun _ _ p base lo hi _ => h _ _ p base lo hi) hg

theorem exact_near (hg : 2≤g) : NearBudget g r n ↔ nearCost g r≤n := by
  constructor
  · exact fun h => (h.to_width hg).lower hg
  · intro room xs z p lo close hi
    unfold nearCost at room
    split at room
    · rename_i special
      rcases special with two|⟨three,big⟩
      · subst g
        obtain ⟨out,h⟩ := p.near_two lo close hi
        exact ⟨out,h.budget room⟩
      · subst g
        obtain ⟨out,h⟩ := p.near_three big lo close hi
        exact ⟨out,h.budget room⟩
    · obtain ⟨out,h⟩ := p.near hg lo close hi
      exact ⟨out,h.budget room⟩

theorem exact_width (hg : 2≤g) : WidthBudget g r n ↔ nearCost g r≤n :=
  ⟨fun h => h.lower hg,fun le => ((exact_near hg).2 le).to_width hg⟩

end FanIn.Star
