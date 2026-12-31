import QfTail

/- Move independent homogeneous gates ahead of the last two mixed ones.
   No topological ordering of the original targets is prescribed. -/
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


theorem Covers.weaken (h : Covers l q d G) (sub : F⊆G) : Covers l q d F :=
  fun _ u=>h _ (sub u)

def Cheap (q d : Int) (G : Cells) :=
  ∃ l,RationalRun l ∧ l.length≤G.length ∧ Covers l q d G

theorem Cheap.simple (c : Cheap q d G) (n : q≠0) (b : Born G z) (s : Simple q z) :
    Cheap q d (z::G) := by
  obtain ⟨l,r,w,k⟩:=c
  obtain ⟨m,e,u⟩:=b.simple r k n s
  exact ⟨_,e.run,by have:=e.bound;rw [List.length_cons];omega,(k.mono e.sub).extend u⟩

theorem Cheap.late (c : Cheap q d G) (n : q≠0) (b : Born G z)
    (mix : ¬Simple q z) (tail : Tail q (z::G) L) :
    Done q d (L++(z::G)) (G.length+1+L.length) := by
  obtain ⟨l,r,w,k⟩:=c
  exact tail.ready n ⟨l,r,.inr ⟨by omega,_,b.pending k mix⟩⟩

theorem two_cheap (n : q≠0) (d : Int) (f : Formal G) (g : mixed q G=2) :
    Cheap q d G := by
  obtain ⟨l,u⟩:=Invoice.exists_full f n d
  exact ⟨_,u.run,(u.second g).1,u.all⟩

theorem used_early (n : q≠0) (d : Int)
    (f : Formal G) (g : mixed q G=2) (born : Born G H) (mix : ¬Simple q H)
    (exit : Edge H y z a b) (iy : y∈H::G) (s : Simple q z) :
    Cheap q d (z::H::G) := by
  obtain ⟨l,run,w,cov⟩:=two_cheap n d f g
  obtain ⟨m,j,c⟩:=(born.pending cov mix).reveal run n exit iy s
  have e:Cheap q d (H::G):=⟨_,j.run,by rw [List.length_cons];have:=j.bound;omega,c⟩
  exact e.simple n ⟨_,List.mem_cons_self,_,iy,_,_,exit⟩ s

theorem three_shape (n : q≠0) (d : Int) (f : Formal G) (g : mixed q G=3) :
    Cheap q d G ∨
    ∃ P H, Formal P ∧ mixed q P=2 ∧ Born P H ∧ ¬Simple q H ∧
        SameG G (H::P) ∧ G.length=P.length+1 := by
  induction f with
  | base => rw [mixed_base] at g;omega
  | @step G x y z a b f ix iy ha hb eq nz ih =>
    have t : Born G z:=⟨_,ix,_,iy,_,_,⟨ha,hb,eq,nz⟩⟩
    rw [mixed_cons] at g
    by_cases s:Simple q z
    · rw [ite_eq_left s,Nat.add_zero] at g
      rcases ih g with low|⟨P,H,fp,hp,hi,hm,w,len⟩
      · exact .inl (low.simple n t s)
      have perm:SameG (z::G) (z::H::P):=w.cons z
      rcases (t.mono w.sub).split with old|⟨u,iu,_,_,out⟩
      · refine .inr ⟨z::P,H,old.formal fp,?_,hi.mono (List.subset_cons_of_subset _ (List.Subset.refl _)),
          hm,?_,by simp [len]⟩
        · simp [mixed_cons,s,hp]
        exact fun a=>(perm a).trans (SameG.swap _ _ _ _)
      obtain ⟨m,r,l,cov⟩:=used_early n d fp hp hi hm out iu s
      exact .inl ⟨m,r,by simpa [len] using l,cov.weaken perm.sub⟩
    rw [ite_eq_right s] at g
    exact .inr ⟨G,z,f,by omega,t,s,fun _=>Iff.rfl,rfl⟩

/-- Only the first target use of the fourth mixed value remains. All
    subsequent simple steps are retained in the quantified suffix. -/
def Terminal (q d : Int) : Prop :=
  ∀ {G H J T Y f g L}, Formal G → mixed q G=2 → Born G H → ¬Simple q H →
    (width q H=2 → PairSep q H) → Born (H::G) J → ¬Simple q J →
    Y∈J::H::G → Edge J Y T f g → Simple q T → Tail q (T::J::H::G) L →
    Done q d ((T::L)++(J::H::G)) (G.length+2+(T::L).length)

theorem ordered (sol : Terminal q d) (n : q≠0)
    (p : Formal G) (u : mixed q G=2)
    (bh : Born G H) (mh : ¬Simple q H) (sep : width q H=2 → PairSep q H)
    (bj : Born (H::G) J) (mj : ¬Simple q J)
    (tail : Tail q (J::H::G) L) :
    Done q d (L++(J::H::G)) (G.length+2+L.length) := by
  induction L generalizing G with
  | nil =>
    obtain ⟨l,r,h,a⟩:=two_cheap n d p u
    refine ⟨l,r,by simp;omega,?_⟩
    intro x t s
    simp only [List.nil_append,List.mem_cons] at t
    rcases t with rfl|rfl|j
    · exact (mj s).elim
    · exact (mh s).elim
    exact a _ j
  | cons T L ih =>
    cases tail with
    | step birth s rest =>
      rcases birth.split with prev|⟨y,iy,f,g,exit⟩
      · have perm:=SameG.swap2 G T J H
        have sfg:SameG ((T::L)++(J::H::G)) (L++(J::H::T::G)):=
          fun x=>((reassoc _ _ _) x).trans ((perm.app L) x)
        rcases prev.split with old|⟨y,iy,a,b,exit⟩
        · have w : mixed q (T::G)=2:=by simp [mixed_cons,s,u]
          have z : H::G ⊆ H::T::G :=
            List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))
          have a:=ih (old.formal p) w
            (bh.mono (List.subset_cons_of_subset _ (List.Subset.refl _))) (bj.mono z)
            (rest.mono perm.sub)
          exact a.mono sfg.sub (by simp only [List.length_cons];omega)
        have c:=used_early n d p u bh mh exit iy s
        have b':=c.late n (bj.mono (List.subset_cons_of_subset T (List.Subset.refl _))) mj
          (rest.mono (SameG.swap (H::G) T J).sub)
        apply b'.mono _ (by simp only [List.length_cons];omega)
        exact (SameG.sub (fun x=>by simp only [List.mem_cons,List.mem_append];grind))
      exact sol p u bh mh sep bj mj iy exit s rest

theorem finish (sol : Terminal q d) (n : q≠0)
    (p : Formal G) (u : mixed q G=4) (sp : Spread q G) (tail : Tail q G L) :
    Done q d (L++G) (G.length+L.length) := by
  induction p generalizing L with
  | base => rw [mixed_base] at u; omega
  | @step G x y z a b p ix iy ha hb eq nz ih =>
    have t : Born G z:=⟨_,ix,_,iy,_,_,⟨ha,hb,eq,nz⟩⟩
    rw [mixed_cons] at u
    by_cases s:Simple q z
    · rw [ite_eq_left s,Nat.add_zero] at u
      have pre : Spread q G:=fun _ h=>sp _ (List.mem_cons_of_mem _ h)
      have w:=ih u pre (.step t s tail)
      exact w.mono (reassoc _ _ _).sym.sub (by simp only [List.length_cons];omega)
    rw [ite_eq_right s] at u
    rcases three_shape n d p (by omega) with c|⟨P,H,fp,hp,bh,mh,w,len⟩
    · exact c.late n t s tail
    have sep:=sp H (List.mem_cons_of_mem _
      ((w H).mpr List.mem_cons_self))
    have a:=ordered sol n fp hp bh mh sep (t.mono w.sub) s
      (tail.mono (w.cons _).sub)
    exact a.mono ((w.cons _).app _).sub (by simp [len])

#print axioms finish
end
end Breakpoint.Project
