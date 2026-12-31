import FsList

/-! Connect an arbitrary old star chain to a larger prescribed prefix.
All uses of an old value in one greedy digit fit a single star step. -/
namespace FanIn.Star
variable {g x v y r : Nat} {xs ys : List Nat}

/-- Greedy expansion of v in the old values, used immediately as
star additions to the current endpoint. The old chain may already
have been extended. At most one gate per old value is necessary. -/
theorem greedy (old : Path g xs) (p : Path g ys)
    (kept : List.IsSuffix xs ys) (small : v<g*xs.headD 1) :
    ∃ out, Made g ys out (ys.headD 1+v) (xs.length+1) := by
  induction xs generalizing ys v with
  | nil =>
    have count : v<g := by simpa using small
    obtain ⟨out,h⟩ := p.copies rfl (List.mem_cons_self ..) count
    rw [Nat.mul_one] at h
    exact ⟨out,h⟩
  | cons a xs ih =>
    have positive : 0<a := old.pos
    have count : v/a<g := (Nat.div_lt_iff_lt_mul positive).2 small
    have prior := retained kept (show a∈1::a::xs by simp)
    obtain ⟨mid,h⟩ := p.copies rfl prior count
    have rem := Nat.lt_of_lt_of_le (Nat.mod_lt v positive) old.last.2
    obtain ⟨out,f⟩ := ih old.last.1 h.path
      (((List.suffix_cons a xs).trans kept).trans h.keep) rem
    rw [h.endpt,Nat.add_assoc,Nat.mul_comm (v/a),Nat.div_add_mod] at f
    exact ⟨out,(h.thenDo f).budget (by rw [List.length_cons]; omega)⟩

/-- Choose the first leading prefix at least x. The multiplier g^k
and final v are exactly the digits omitted from that prefix. -/
theorem leading (hg : 2≤g) (positive : 0<x) (lo : x≤y) (hi : y<g^r) :
    ∃ z k v, x≤z ∧ z<g*x ∧ k<r ∧ v<g^k ∧ y=g^k*z+v := by
  induction r generalizing y with
  | zero => simp at hi; omega
  | succ r ih =>
    by_cases small : y<g*x
    · exact ⟨y,0,0,lo,small,Nat.zero_lt_succ _,by simp,by simp⟩
    have pos : 0<g := by omega
    have lower : x≤y/g := (Nat.le_div_iff_mul_le pos).2
      (by rw [Nat.mul_comm x]; omega)
    have upper : y/g<g^r := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [←Nat.pow_succ])
    obtain ⟨z,k,v,l,h,len,bound,eq⟩ := ih lower upper
    refine ⟨z,k+1,g*v+y%g,l,h,by omega,?_,?_⟩
    · have count := Nat.mul_le_mul_left g (show v+1≤g^k from bound)
      rw [Nat.mul_succ,Nat.mul_comm g (g^k)] at count
      rw [Nat.pow_succ]
      have := Nat.mod_lt y pos
      omega
    · have same := Nat.div_add_mod y g
      rw [eq,Nat.mul_add,Nat.add_assoc] at same
      rw [Nat.pow_succ,Nat.mul_comm (g^k),Nat.mul_assoc]
      exact same.symm

/-- No special knowledge of how the old chain was produced is needed.
The bridge uses at most s+1+2(r-1) extra star steps, s its old length. -/
theorem Path.bridge (p : Path g xs) (hg : 2≤g)
    (lo : xs.headD 1≤y) (hi : y<g^r) :
    ∃ out, Made g xs out y (xs.length+1+2*(r-1)) := by
  obtain ⟨z,k,v,large,small,bits,digits,eq⟩ := leading hg p.pos lo hi
  obtain ⟨mid,h⟩ := greedy (v:=z-xs.headD 1) p p ⟨[],rfl⟩ (by omega)
  rw [Nat.add_sub_of_le large] at h
  obtain ⟨out,f⟩ := h.path.digits hg h.endpt digits
  rw [←eq] at f
  exact ⟨out,(h.thenDo f).budget (by omega)⟩

theorem Path.bridge_any (p : Path g xs) (hg : 2≤g) (lo : xs.headD 1≤y) :
    ∃ out, Made g xs out y (xs.length+1+2*(width g (y+1)-1)) :=
  p.bridge hg lo (width_spec hg (y+1)).2.1

end FanIn.Star
