import SlReview

namespace Shift.RNC
open Shift.Count Shift.Positive

/-- RNC 2003, section 2. Instructions are stored last one first.
    The optional zero multiplier still consumes a full instruction. -/
inductive Code : List Nat → Prop where
  | empty : Code []
  | step {us : List Nat} {x y z : Nat} (h : Code us)
      (hx : x ∈ 1 :: us) (hy : y ∈ 1 :: us)
      (s : Int) (hs : s = -1 ∨ s = 0 ∨ s = 1) (c : Nat)
      (rule : z = (s*x + (2:Int)^c*y).natAbs) : Code (z :: us)

def Accept (g x : Nat) : Prop :=
  ∃ us, Code us ∧ us.length ≤ g ∧ us.headD 1 = x

theorem cut {us : List Nat} (h : Code us) {x : Nat} (hx : x ∈ 1 :: us) :
    Accept us.length x := by
  induction h with
  | empty =>
    have : x = 1 := by simpa using hx
    exact ⟨[], .empty, Nat.le_refl _, this.symm⟩
  | @step us a b z prev ha hb s hs c eq ih =>
    by_cases e : z = x
    · exact ⟨_,.step prev ha hb s hs c eq,Nat.le_refl _,e⟩
    have hx' : x ∈ 1 :: us := by
      simp only [List.mem_cons] at hx ⊢
      grind
    obtain ⟨l,p,g,endpt⟩ := ih hx'
    exact ⟨l,p,Nat.le.step g,endpt⟩

theorem from_positive {x : Nat} {a : List Gate} (h : Legal x a) :
    Code (a.map Gate.val) := by
  induction h with
  | empty => exact .empty
  | @step a g _ hl hh _ _ ih =>
    refine Code.step (x:=g.low) (y:=g.high) ih
      (List.mem_cons.mpr hl.2) (List.mem_cons.mpr hh.2) 1 (by decide) g.shift ?_
    apply Eq.symm
    apply Int.natAbs_eq_iff.mpr
    exact Or.inl (by simp [Gate.val])

theorem contains_positive {x : Nat} {a : List Gate} (h : Legal x a) (hx : Has a x) :
    Accept a.length x := by
  simpa using cut (from_positive h) (List.mem_cons.mpr hx.2)

def Included (us : List Nat) (zs : List Int) : Prop :=
  ∀ x ∈ 1 :: us, ∃ y ∈ (1:Int) :: zs, ∃ (s : Bool) (p : Nat), (x:Int) = scale s p y

theorem extend {us : List Nat} {zs : List Int} {z : Nat} (h : Included us zs)
    {vs : List Int} (sup : zs ⊆ vs)
    {y : Int} (hy : y ∈ (1:Int) :: vs) (s : Bool) (p : Nat) (eq : (z:Int) = scale s p y) :
    Included (z :: us) vs := by
  intro x hx
  by_cases e : x = z
  · exact ⟨y,hy,s,p,e.symm ▸ eq⟩
  obtain ⟨a,ha,r,q,hq⟩ := h x (by simp only [List.mem_cons] at hx ⊢; grind)
  rw [List.mem_cons] at ha
  exact ⟨a,List.mem_cons.mpr (ha.imp_right (fun h => sup h)),r,q,hq⟩

theorem orient {x : Int} {z : Nat} (eq : z = x.natAbs) :
    ∃ s, (z:Int) = scale s 0 x := by
  rcases Int.natAbs_eq_iff.mp eq.symm with hp | hn
  · exact ⟨false, by rw [no_scale,hp]⟩
  · exact ⟨true, by simp [scale,sign,hn]⟩

theorem compile {us : List Nat} (h : Code us) :
    ∃ zs, Hist zs ∧ zs.length ≤ us.length ∧ Included us zs := by
  induction h with
  | empty =>
    refine ⟨[],.base,Nat.le_refl _,?_⟩
    intro x hx
    have h1 : x = 1 := by simpa using hx
    exact ⟨1,by simp,false,0,by rw [no_scale,h1]; rfl⟩
  | @step us x y z _ hx hy s hs c eq ih =>
    obtain ⟨zs,hz,hg,inc⟩ := ih
    obtain ⟨a,ha,i,p,hp⟩ := inc x hx
    obtain ⟨b,hb,j,q,hq⟩ := inc y hy
    obtain ⟨t,ht⟩ := orient eq
    have ey : (2:Int)^c*y = scale j (c+q) b := by
      rw [hq]
      simpa [scale,sign] using double_scale false j c q b
    rw [ey] at ht
    by_cases e : s = 0
    · rw [e,Int.zero_mul,Int.zero_add,double_scale,Nat.zero_add] at ht
      exact ⟨zs,hz,Nat.le.step hg,extend inc (by exact List.Subset.refl _) hb _ _ ht⟩
    obtain ⟨u,eu⟩ : ∃ u, s*x = scale u p a := by
      obtain ⟨v,hv⟩ : ∃ v, s = sign v := by
        rcases hs with h1|h2|h3
        · exact ⟨true,h1⟩
        · exact False.elim (e h2)
        · exact ⟨false,h3⟩
      refine ⟨v ^^ i,?_⟩
      rw [hp,hv]
      simpa [scale,sign] using double_scale v i 0 p a
    rw [eu] at ht
    let m := scale u p a + scale j (c+q) b
    refine ⟨m :: zs,Hist.add hz ha hb u j p (c+q) 0 (by simp [m]),
      Nat.succ_le_succ hg,?_⟩
    exact extend inc (List.subset_cons_of_subset _ (List.Subset.refl _)) (by simp [m]) t 0 ht

theorem embed {g x : Nat} (h : Accept g x) : Makes g x := by
  obtain ⟨us,hu,hg,rfl⟩ := h
  obtain ⟨zs,hz,hg',inc⟩ := compile hu
  obtain ⟨a,ha,i,p,hp⟩ := inc (us.headD 1) (by cases us <;> simp)
  exact ⟨zs,hz,Nat.le_trans hg' hg,a,ha,i,p,0,by rw [no_scale,hp]⟩


theorem all_odd {x : Nat} (hx : x%2 = 1) : ∃ g, Accept g x := by
  obtain ⟨a,h,ha,_⟩ := upper (w:=x) (b:=1) (L:=1) hx Nat.lt_two_pow_self
    (by decide) (by decide)
  exact ⟨_,contains_positive h ha⟩

noncomputable def lengthOpt (x : Nat) :=
  if h : x%2 = 1 then Classical.choose (smallest (all_odd h)) else 0

theorem exact_cost {x : Nat} (hx : x%2 = 1) :
    Accept (lengthOpt x) x ∧ ∀ c, Accept c x → lengthOpt x ≤ c := by
  unfold lengthOpt
  rw [dite_eq_left hx]
  exact Classical.choose_spec (smallest (all_odd hx))

theorem rnc_between : Between lengthOpt :=
  ⟨fun _ hx => embed (exact_cost hx).1,
   fun _ _ h hx => (exact_cost hx.1).2 _ (contains_positive h hx)⟩

/-- Sharp leading term also in the acceptable-sequence model. -/
theorem rnc_law :
    ∀ m : Nat, 0 < m → ∃ w₀ : Nat, ∀ t : Nat, w₀ ≤ t+2 →
      Sharp lengthOpt m t :=
  limit_law rnc_between

end Shift.RNC

#print axioms Shift.RNC.embed
#print axioms Shift.RNC.exact_cost
#print axioms Shift.RNC.rnc_law
