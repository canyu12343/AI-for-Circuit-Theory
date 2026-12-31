import QfJoint

/- Replay every later simple gate without materializing H and J.
   The replay is chronological. Its input can be a different run from
   the one used to establish the separation of classes. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

variable {H J T U V X Y A B P : Poly} {c e f g : Mon} {F R L : Cells} {bgt : Nat}


def Adapt (q d : Int) (H J : Poly) (F : Cells) (l : List Rat) : Prop :=
  ∀ {G z m}, G ⊆ F → l⊆m → RationalRun m → Covers m q d G →
    Born (J::H::G) z → Simple q z → ∃ p, Add m p 1 ∧ Shows p q d z

theorem Tail.bypass (u : Tail q (J::H::G) L)
    (hm : ¬Simple q H) (jm : ¬Simple q J) (r : RationalRun l)
    (c : Covers l q d G) (cost : l.length≤k)
    (a0 : Adapt q d H J (L++G) l) :
    Done q d (L++(J::H::G)) (k+L.length) := by
  induction L generalizing G k l with
  | nil =>
    refine ⟨l,r,by simp;exact cost,?_⟩
    intro x hx s
    simp only [List.nil_append,List.mem_cons] at hx
    rcases hx with rfl|rfl|h
    · exact (jm s).elim
    · exact (hm s).elim
    exact c _ h
  | cons z L ih =>
    cases u with
    | step b s t =>
      obtain ⟨m,j,v⟩:=a0 (fun _ w=>List.mem_append.mpr (.inr w)) (List.Subset.refl _) r c b s
      have a : Adapt q d H J (L++(z::G)) m := by
        intro F y p sub rel
        exact a0 (List.Subset.trans sub (reassoc _ _ _).sym.sub)
          (List.Subset.trans j.sub rel)
      have w:=ih (t.mono (SameG.swap2 _ _ _ _).sub) j.run ((c.mono j.sub).extend v)
        (show m.length≤k+1 by have:=j.bound;omega) a
      exact (w.mono ((SameG.swap2 _ _ _ _).app L).sub (Nat.le_refl _)).prev

theorem adapt_single (n : q≠0) (h : Separated q d H)
    (j : Shows l q d J) (apart : Excludes q d H J)
    (old : ∀ y∈F,Excludes q d H y) : Adapt q d H J F l := by
  intro G z m sub rel run cov b s
  rcases (b.mono (SameG.swap G J H).sub).split with ready|⟨y,hy,_,_,e⟩
  · exact ready.simple run (cov.extend (j.mono rel)) n s
  rcases List.mem_cons.mp hy with rfl|hy
  · exact (h.no_self n e s).elim
  apply False.elim
  apply h.no_distinct n e s
  rcases List.mem_cons.mp hy with rfl|hy
  · exact apart
  exact old _ (sub hy)

theorem Joint.adapt (h : Joint q d H J T f g i)
    (n : q≠0) (known : Shows l q d T)
    (old : ∀ y∈F,Excludes q d H y ∧ Absent q d (comp q d J (i-f.s)) y) :
    Adapt q d H J F l := by
  intro G z m sub rel run cov b s
  rcases b.split with pre|⟨y,hy,_,_,e⟩
  · rcases pre.split with ready|⟨y,hy,_,_,e⟩
    · exact ready.simple run cov n s
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (h.clear.sep.no_self n e s).elim
    exact (h.clear.sep.no_distinct n e s (old _ (sub hy)).1).elim
  rcases List.mem_cons.mp hy with rfl|hy
  · exact (h.separated.no_self n e s).elim
  rcases List.mem_cons.mp hy with rfl|hy
  · exact ⟨_,.skip run _,h.reuse n e s (known.mono rel)⟩
  exact (h.no_old e s (old _ (sub hy)).1 (old _ (sub hy)).2).elim

#print axioms Tail.bypass
#print axioms Joint.adapt
end
end Breakpoint.Project
