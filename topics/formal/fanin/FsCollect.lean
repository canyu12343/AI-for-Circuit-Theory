import FsWeight

namespace FanIn.Star
variable {g n v u y : Nat} {xs ys : List Nat}

theorem Path.rule (h : Path g (v::xs)) :
    ∃ rest : List Nat, 1≤rest.length ∧ rest.length<g ∧ (∀ y∈rest, y∈1::xs) ∧
      v=xs.headD 1+rest.sum := by
  cases h with
  | step _ rest lo hi old => exact ⟨rest,lo,hi,old,rfl⟩

theorem Path.suffix_le (h : Path g (ys++xs)) : xs.headD 1≤(ys++xs).headD 1 :=
  (h.info.1 _ (retained (show List.IsSuffix xs (ys++xs) from ⟨ys,rfl⟩) (current xs))).2

theorem Path.old_only (h : Path g (ys++xs)) (mem : u∈1::(ys++xs))
    (small : u<xs.headD 1) : u∈1::xs := by
  induction ys with
  | nil => exact mem
  | cons v ys ih =>
    have high := h.suffix_le
    rw [List.cons_append,List.headD_cons] at high
    rw [List.cons_append] at mem
    apply ih h.last.1
    simp only [List.mem_cons] at mem ⊢
    rcases mem with e|e|old
    · exact .inl e
    · omega
    · exact .inr old

def Simple (g : Nat) (xs : List Nat) : Prop :=
  ∀ v∈1::xs, v<xs.headD 1 → Atomic g v

private theorem member_le {l : List Nat} (h : u∈l) : u≤l.sum := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  rw [List.sum_append,List.sum_cons]
  omega

theorem collect (base : Simple g xs) (h : Path g (ys++xs))
    (close : (ys++xs).headD 1<2*xs.headD 1) :
    ∃ zs : List Nat, (∀ u∈zs, Atomic g u) ∧
      (ys++xs).headD 1=xs.headD 1+zs.sum ∧ zs.length≤(g-1)*ys.length := by
  induction ys with
  | nil => exact ⟨[],by simp⟩
  | cons a ys ih =>
    rw [List.cons_append] at h close ⊢
    rw [List.headD_cons] at close ⊢
    obtain ⟨rest,_,bound,old,eq⟩ := h.rule
    have before := h.last.1
    have lower := before.suffix_le
    obtain ⟨zs,all,prior,len⟩ := ih before (by omega)
    refine ⟨zs++rest,?_,by rw [List.sum_append];omega,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with mem|mem
      · exact all _ mem
      have := member_le mem
      have sm : u<xs.headD 1 := by omega
      exact base _ (before.old_only (old _ mem) sm) sm
    · rw [List.length_append,List.length_cons,Nat.mul_succ]
      omega

theorem obstruction (hg : 2≤g) (base : Simple g xs) (step : Made g xs ys y n)
    (close : y<2*xs.headD 1) (delta : y=xs.headD 1+(2*g^n-1)) : False := by
  obtain ⟨pre,eq⟩ := step.keep
  subst ys
  have val := step.endpt
  have price := step.cost
  rw [List.length_append] at price
  obtain ⟨zs,all,sum,len⟩ := collect base step.path (by omega)
  have pay := Nat.mul_le_mul_left (g-1) (show pre.length≤n by omega)
  have pos : 0<g^n := Nat.pow_pos (by omega)
  have := ones_weight (n:=n) hg zs all (by omega)
  omega

end FanIn.Star
