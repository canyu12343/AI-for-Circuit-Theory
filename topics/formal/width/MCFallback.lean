import MCGeneral

/- A signed-digit fallback. Removing ±1 and all factors of two drops
at least two bits, except for the terminal value 3. -/
namespace Safe.Dyad
open Gap
variable {w : Nat} {x : Int} {l T : List Int}

def ValidInput (w : Nat) (T : List Int) := ∀ a∈T, 0<a ∧ IsOdd a ∧ a<2^w

theorem digit (lw : 3≤w) (px : 1<x) (ox : IsOdd x) (hi : x<2^w) :
    ∃ a : Int, 0<a ∧ IsOdd a ∧ a<2^(w-2) ∧ Gate a 1 x := by
  obtain ⟨v,hv⟩ := ox
  have step : ∃ y : Int, 0<y ∧ (4*y=x+1 ∨ 4*y=x-1) := by
    by_cases even : v%2=0
    · exact ⟨v/2,by omega⟩
    exact ⟨v/2+1,by omega⟩
  obtain ⟨y,py,e⟩ := step
  obtain ⟨p,a,tmp⟩ := decomp y
  obtain ⟨oa,eq⟩ := tmp py
  have ph := pow_pos p
  have pa : 0<a := by
    by_cases hh : 0<a
    · exact hh
    have := Int.mul_le_mul_of_nonneg_left (by omega : a≤0) (by omega : (0:Int)≤2^p)
    omega
  have le := Int.mul_le_mul_of_nonneg_right (by omega : (1:Int)≤2^p) (by omega : 0≤a)
  have less : a<2^(w-2) := by
    have pow : (2:Int)^w=4*2^(w-2) := by
      rw [show w=2+(w-2) by omega]
      rw [Int.pow_add,show 2+(w-2)-2=w-2 by omega]
      rfl
    obtain ⟨z,hz⟩ := even_scaled (by omega : 0<w-2) 1
    obtain ⟨u,hu⟩ := oa
    omega
  refine ⟨a,pa,oa,less,.inl ⟨2+p,by omega,?_⟩⟩
  rw [Int.pow_add,Int.mul_assoc,←eq]
  omega

theorem three_gate : Gate 1 1 3 := .inl ⟨2,by decide,.inl (by decide)⟩

theorem append_digit (w : Nat) (x : Int) (px : 0<x) (ox : IsOdd x) (hi : x<2^w)
    (c : Circuit l) :
    ∃ m, Circuit m ∧ l⊆m ∧ x∈1::m ∧ m.length≤l.length+w/2 := by
  induction w using Nat.strongRecOn generalizing x with
  | ind w ih =>
    by_cases one : x=1
    · exact ⟨l,c,List.Subset.refl _,by simp [one],by omega⟩
    by_cases small : w≤2
    · have hi4 := pow_le small
      obtain ⟨v,hv⟩ := ox
      have lo : 2≤w := by
        by_cases lt : w≤1
        · have := pow_le lt;omega
        omega
      have eq : x=3 := by omega
      rw [eq]
      exact ⟨3::l,.push c (a:=1) (b:=1) (by simp) (by simp) three_gate
        (by decide) ⟨1,rfl⟩,List.subset_cons_of_subset _ (List.Subset.refl _),by simp,
        by rw [List.length_cons];omega⟩
    obtain ⟨a,pa,oa,lim,g⟩ := digit (by omega) (by omega) ox hi
    obtain ⟨m,cm,sub,ha,len⟩ := ih (w-2) (by omega) a pa oa lim
    exact ⟨x::m,.push cm ha List.mem_cons_self g px ox,
      List.subset_cons_of_subset _ sub,by simp,by rw [List.length_cons];omega⟩

theorem fallback (ok : ValidInput w T) :
    ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤T.length*(w/2) := by
  induction T with
  | nil => exact ⟨[],.root,by simp [Outputs],by simp⟩
  | cons x T ih =>
    obtain ⟨⟨px,ox,hi⟩,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨l,c,out,len⟩ := ih tail
    obtain ⟨m,cm,sub,hx,lm⟩ := append_digit w x px ox hi c
    refine ⟨m,cm,?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with e|old
      · rwa [e]
      exact extend_one sub (out z old)
    rw [List.length_cons,Nat.succ_mul]
    omega

def fallbackExtra (w n : Nat) := n*(w/2-1)

/-- Safe width depending only on the target count and input bit bound.
No incumbent circuit or unknown optimum appears in the hypotheses. -/
theorem total (w : Nat) (T : List Int) (hw : 1≤w) (nd : T.Nodup)
    (no1 : 1∉T) (ok : ValidInput w T) :
    ∃ l, Circuit l ∧ Outputs T l ∧ Fits (width w (fallbackExtra w T.length)) l ∧
      ∀ m, Circuit m → Outputs T m → l.length≤m.length := by
  obtain ⟨l,c,out,len⟩ := fallback ok
  have fit : Fits w T := fun t ht => (ok t ht).2.2
  refine optimum_in_cap w _ T hw nd no1 fit ⟨l,c,out,?_⟩
  have le := Nat.mul_le_mul_left T.length (show w/2≤1+(w/2-1) by omega)
  rw [Nat.mul_add,Nat.mul_one] at le
  exact Nat.le_trans len le

#print axioms fallback
#print axioms total
end Safe.Dyad
