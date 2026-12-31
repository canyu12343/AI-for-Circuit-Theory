import FsStar

namespace FanIn.Star
variable {g x y k b v : Nat} {xs ys : List Nat}

theorem Path.one (p : Path g xs) (atX : xs.headD 1=x)
    (rest : List Nat) (lo : 1≤rest.length) (hi : rest.length<g)
    (old : ∀ z∈rest, z∈1::xs) :
    ∃ ys, Made g xs ys (x+rest.sum) 1 := by
  subst x
  exact ⟨_,.step p rest lo hi old,List.suffix_cons _ _,rfl,Nat.le_refl _⟩

/-- Any k copies of an old value can be added at once for 1≤k<g.
The case k=0 uses no gate. -/
theorem Path.copies (p : Path g xs) (atX : xs.headD 1=x)
    (old : y∈1::xs) (count : k<g) :
    ∃ ys, Made g xs ys (x+k*y) 1 := by
  by_cases zero : k=0
  · rw [zero,Nat.zero_mul,Nat.add_zero]
    exact ⟨_,.same p atX _⟩
  have len := List.length_replicate (n:=k) (a:=y)
  have kept : ∀ z∈List.replicate k y, z∈1::xs :=
    fun _ h => (List.mem_replicate.mp h).2.symm ▸ old
  rw [←List.sum_replicate_nat]
  exact p.one atX _ (by omega) (by omega) kept

theorem Path.full (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x) :
    ∃ ys, Made g xs ys (g*x) 1 := by
  have old : x∈1::xs := atX ▸ current xs
  have eq : x+(g-1)*x=g*x := by
    rw [Nat.add_comm,←Nat.succ_mul,show (g-1).succ=g by omega]
  rw [←eq]
  exact p.copies atX old (by omega)

theorem Path.walk (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x) (b : Nat) :
    ∃ ys, Made g xs ys (g^b*x) b := by
  induction b with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact ⟨_,.same p atX _⟩
  | succ b ih =>
    obtain ⟨mid,h⟩ := ih
    obtain ⟨out,f⟩ := h.path.full hg h.endpt
    rw [Nat.pow_succ,Nat.mul_comm (g^b),Nat.mul_assoc]
    exact ⟨out,h.thenDo f⟩

/-- Uses exactly g inputs in the appended star gate. -/
theorem Path.insert (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (old : y∈1::xs) : ∃ ys, Made g xs ys ((g-1)*x+y) 1 := by
  let rest := y :: List.replicate (g-2) x
  have len : rest.length=g-1 := by simp [rest]; omega
  have keep : ∀ z∈rest, z∈1::xs := by
    intro z hz
    rcases List.mem_cons.mp hz with e|h
    · exact e.symm ▸ old
    · rw [(List.mem_replicate.mp h).2,←atX]
      exact current _
  have eq : x+rest.sum=(g-1)*x+y := by
    have split : (g-2)*x+x=(g-1)*x := by
      rw [←Nat.succ_mul,show (g-2).succ=g-1 by omega]
    simp only [rest,List.sum_cons,List.sum_replicate_nat]
    omega
  rw [←eq]
  exact p.one atX _ (by omega) (by omega) keep

theorem Path.translate (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (terms : List Nat) (old : ∀ y∈terms, y∈1::xs) :
    ∃ ys, Made g xs ys (x+terms.sum) terms.length := by
  induction terms with
  | nil =>
    rw [List.sum_nil,Nat.add_zero]
    exact ⟨_,.same p atX _⟩
  | cons t ts ih =>
    obtain ⟨mid,h⟩ := ih (fun z hz => old z (List.mem_cons_of_mem _ hz))
    obtain ⟨out,f⟩ := h.path.copies h.endpt (h.saved (old t (List.mem_cons_self ..)))
      (show 1<g by omega)
    rw [Nat.one_mul,show x+ts.sum+t=x+(t::ts).sum by rw [List.sum_cons];omega] at f
    exact ⟨out,h.thenDo f⟩

end FanIn.Star
