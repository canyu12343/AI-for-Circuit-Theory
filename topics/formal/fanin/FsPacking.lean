import FsPotential

/-!
Any already paid star chain, even a very long one, suffices. The
greedy multiset has potential at most v+1 for a difference v.
It can be added in batches of g-1 old arguments.
-/
namespace FanIn.Star

variable {g x n b v a c t : Nat} {xs ys : List Nat}

private theorem growth (eq : v=c*a+t) (rem : t<a) :
    (t+1)*(c+1)≤v+1 := by
  have le := Nat.mul_le_mul_left c (show t+1≤a from rem)
  rw [Nat.mul_comm (t+1),Nat.succ_mul]
  omega

/-- Exact expansion v=sum zs, with a quantitative bound on the
total number of copies across all nonzero digits. -/
theorem Path.expand (h : Path g xs) (hg : 2≤g)
    (small : v<g*xs.headD 1) :
    ∃ zs : List Nat, zs.sum=v ∧ (∀ u∈zs, u∈1::xs) ∧ Fits g zs.length (v+1) := by
  induction xs generalizing v with
  | nil =>
    have cap : v<g := by simpa using small
    have bound := (Fits.init hg (Nat.le_refl 1)).append cap
    simp only [Nat.zero_add,Nat.one_mul] at bound
    refine ⟨List.replicate v 1,by simp [List.sum_replicate_nat],?_,?_⟩
    · intro u hu
      rw [(List.mem_replicate.mp hu).2]
      exact List.mem_cons_self ..
    · rw [List.length_replicate]
      exact bound
  | cons a xs ih =>
    rw [List.headD_cons] at small
    have pos : 0<a := h.pos
    have count : v/a<g := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    have rem := Nat.mod_lt v pos
    obtain ⟨zs,sum,old,fit⟩ := ih h.last.1 (Nat.lt_of_lt_of_le rem h.last.2)
    have eq : v=v/a*a+v%a := by rw [Nat.mul_comm (v/a),Nat.div_add_mod]
    refine ⟨zs++List.replicate (v/a) a,?_,?_,?_⟩
    · rw [List.sum_append,List.sum_replicate_nat,sum,Nat.add_comm]
      exact eq.symm
    · intro u hu
      rcases List.mem_append.mp hu with left|right
      · exact retained (List.suffix_cons a xs) (old _ left)
      · rw [(List.mem_replicate.mp right).2]
        simp
    · rw [List.length_append,List.length_replicate]
      exact (fit.append count).raise (growth eq rem)

/-- Pack up to g-1 old arguments into each step, using the current
endpoint as its first argument. No sorting of old values is needed. -/
theorem Path.batch (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (old : ∀ u∈ys, u∈1::xs) (cap : ys.length≤(g-1)*n) :
    ∃ out, Made g xs out (x+ys.sum) n := by
  induction n generalizing xs ys x with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (show ys.length=0 by omega)
    rw [empty,List.sum_nil,Nat.add_zero]
    exact ⟨xs,.same p atX 0⟩
  | succ n ih =>
    by_cases empty : ys=[]
    · rw [empty,List.sum_nil,Nat.add_zero]
      exact ⟨xs,.same p atX _⟩
    let first := ys.take (g-1)
    let last := ys.drop (g-1)
    have split : first++last=ys := List.take_append_drop _ _
    have size : first.length=min (g-1) ys.length := List.length_take
    have pos : 0<ys.length := by
      apply Nat.lt_of_not_ge
      intro neg
      exact empty (List.eq_nil_of_length_eq_zero (by omega))
    have low : 1≤first.length := by omega
    have high : first.length<g := by omega
    have head : ∀ u∈first, u∈1::xs := by
      intro u hu
      apply old
      rw [←split]
      exact List.mem_append.mpr (.inl hu)
    obtain ⟨mid,h⟩ := p.one atX first low high head
    have tail : ∀ u∈last, u∈1::mid := by
      intro u hu
      apply h.saved
      apply old
      rw [←split]
      exact List.mem_append.mpr (.inr hu)
    have room : last.length≤(g-1)*n := by
      rw [Nat.mul_succ] at cap
      have count := congrArg List.length split
      rw [List.length_append] at count
      omega
    obtain ⟨out,f⟩ := ih h.path h.endpt tail room
    rw [Nat.add_assoc,←List.sum_append,split] at f
    exact ⟨out,(h.thenDo f).budget (by omega)⟩

end FanIn.Star
