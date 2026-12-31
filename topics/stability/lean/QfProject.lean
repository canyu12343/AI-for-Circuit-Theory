import QfGrade

/- Project components to an ordinary rational circuit. The group relation
   includes signed powers with negative exponents. Zero is free. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

def Know (l : List Rat) (v : Rat) : Prop :=
  v=0 ∨ ∃ x∈l, DyadicEq v x

theorem Know.zero (l : List Rat) : Know l 0 := .inl rfl
theorem Know.of_mem (h : v∈l) : Know l v := .inr ⟨_,h,.refl v⟩

theorem Know.of_class (u : Know l v) (h : DyadicEq w v) : Know l w := by
  rcases u with rfl|⟨z,p,e⟩
  · obtain ⟨_,_,rfl⟩:=h
    exact .inl (Rat.mul_zero _)
  exact .inr ⟨_,p,h.trans e⟩

theorem Know.scale (u : Know l v) (h : SignedPower r) : Know l (r*v) :=
  u.of_class ⟨r,h,rfl⟩

theorem Know.unscale (u : Know l (r*v)) (h : SignedPower r) : Know l v :=
  u.of_class (DyadicEq.symm ⟨r,h,rfl⟩)

theorem Know.mono (u : Know l v) (e : l⊆m) : Know m v := by
  rcases u with z|⟨x,p,d⟩
  · exact .inl z
  exact .inr ⟨_,e p,d⟩

theorem Know.shift (u : Know l (comp q d x i)) (n : q≠0) (h : i%q=j%q) :
    Know l (comp q d x j) :=
  u.of_class (comp_eq n h.symm _ _)

def Shows (l : List Rat) (q d : Int) (x : Poly) := ∀ i,Know l (comp q d x i)
def Covers (l : List Rat) (q d : Int) (G : Cells) := ∀ x∈G,Shows l q d x

theorem Shows.mono (u : Shows l q d x) (e : l⊆m) : Shows m q d x :=
  fun i => (u i).mono e

theorem Covers.mono (u : Covers l q d G) (e : l⊆m) : Covers m q d G :=
  fun x h => (u x h).mono e

theorem Covers.extend (u : Covers l q d G) (v : Shows l q d z) : Covers l q d (z::G) := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact v
  exact u _ h

theorem Shows.of_one (p : Simple q x) (n : q≠0)
    (a : Active q x i) (w : Know l (comp q d x i)) : Shows l q d x := by
  intro j
  by_cases t:Active q x j
  · exact w.shift n (p.eq a t)
  exact .inl (comp_zero t _)

theorem base_show (n : q≠0) (d : Int) : Shows [1] q d [1] :=
  Shows.of_one (base_simple _) n (base_active _) (Know.of_mem (by rw [base_one];simp))

structure Add (l m : List Rat) (k : Nat) : Prop where
  run : RationalRun m
  sub : l⊆m
  bound : m.length ≤ l.length+k

theorem Add.skip (h : RationalRun l) (k : Nat) : Add l l k :=
  ⟨h,List.Subset.refl _,by omega⟩

theorem Add.weaken {t : Nat} (h : Add l m k) (a : k≤t) : Add l m t :=
  ⟨h.run,h.sub,by have:=h.bound;omega⟩

theorem Add.chain {t : Nat} (h : Add l m k) (g : Add m p t) : Add l p (k+t) :=
  ⟨g.run,List.Subset.trans h.sub g.sub,by have:=h.bound;have:=g.bound;omega⟩

theorem Know.buy (h : RationalRun l) (v0 : Know l v) (w0 : Know l w) :
    ∃ m,Add l m 1 ∧ Know m (v+w) := by
  rcases v0 with rfl|⟨x,px,a,ha,rfl⟩
  · rw [Rat.zero_add];exact ⟨_,.skip h _,w0⟩
  rcases w0 with rfl|⟨y,py,b,hb,rfl⟩
  · rw [Rat.add_zero];exact ⟨_,.skip h _,(Know.of_mem px).scale ha⟩
  exact ⟨_,⟨.step h px py ha hb,List.subset_cons_of_subset _ (List.Subset.refl _),
    by simp⟩,.of_mem List.mem_cons_self⟩

namespace Edge

theorem one (e : Edge x y z a b) (h : RationalRun l)
    (p : Shows l q d x) (t : Shows l q d y) (i : Int) :
    ∃ m,Add l m 1 ∧ Know m (comp q d z i) := by
  rw [e.component]
  exact Know.buy h ((p _).scale e.ca) ((t _).scale e.cb)

theorem few (e : Edge x y z a b) (h : RationalRun l)
    (p : Shows l q d x) (t : Shows l q d y) (I : List Int) :
    ∃ m,Add l m I.length ∧ ∀ i∈I, Know m (comp q d z i) := by
  induction I with
  | nil => exact ⟨_,.skip h _,by simp⟩
  | cons i I ih =>
    obtain ⟨m,r,g⟩:=ih
    obtain ⟨w,j,u⟩:=e.one r.run (p.mono r.sub) (t.mono r.sub) i
    refine ⟨w,r.chain j,?_⟩
    intro k s
    rcases List.mem_cons.mp s with rfl|s
    · exact u
    exact (g _ s).mono j.sub

theorem simple (e : Edge x y z a b) (h : RationalRun l)
    (p : Shows l q d x) (t : Shows l q d y) (n : q≠0) (a0 : Simple q z) :
    ∃ m, Add l m 1 ∧ Shows m q d z := by
  obtain ⟨i,u⟩:=e.nz
  obtain ⟨m,r,j⟩:=e.one h p t i
  exact ⟨m,r,Shows.of_one a0 n ⟨i,rfl,u⟩ j⟩

theorem pay (e : Edge x y z a b) (h : RationalRun l)
    (p : Shows l q d x) (t : Shows l q d y) (n : q≠0) :
    ∃ m, Add l m (paid q x y z a b).length ∧ Shows m q d z := by
  obtain ⟨m,r,j⟩:=e.few h p t (paid q x y z a b)
  refine ⟨m,r,?_⟩
  intro i
  by_cases hz:Active q z i
  · by_cases hx:Active q x (i-a.s)
    · by_cases hy:Active q y (i-b.s)
      · have w : i%q ∈ paid q x y z a b := mem_paid.mpr ⟨mem_res.mpr hz,
          (act_congr (sub_congr (Int.emod_emod _ _) _)).mpr hx,
          (act_congr (sub_congr (Int.emod_emod _ _) _)).mpr hy⟩
        exact (j _ w).shift n (Int.emod_emod _ _)
      rw [e.component,comp_zero hy,Rat.mul_zero,Rat.add_zero]
      exact ((p _).scale e.ca).mono r.sub
    rw [e.component,comp_zero hx,Rat.mul_zero,Rat.zero_add]
    exact ((t _).scale e.cb).mono r.sub
  exact .inl (comp_zero hz _)
end Edge
end
end Breakpoint.Project
