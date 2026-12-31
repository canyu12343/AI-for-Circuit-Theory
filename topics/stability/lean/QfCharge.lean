import QfLast

/- First mixed vertex is free. Second and third are amortized jointly.
   When a fourth is needed we lose at most one gate. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

def mixed (q : Int) (G : Cells) := G.countP (fun x=>decide (¬ Simple q x))

theorem mixed_cons (q : Int) (G : Cells) (z : Poly) :
    mixed q (z::G)=mixed q G + if Simple q z then 0 else 1 := by
  by_cases s:Simple q z <;> simp [mixed,s]

theorem mixed_base (q : Int) : mixed q [[1]]=0 := by simp [mixed,base_simple]

theorem first_width (m : mixed q G=0) (x : Poly) (h : x∈G) : width q x≤1 := by
  induction G with
  | nil => simp at h
  | cons z G ih =>
    rw [mixed_cons] at m
    split at m
    · rename_i e
      rcases List.mem_cons.mp h with rfl|k
      · exact e
      exact ih (by omega) k
    omega

structure Invoice (l : List Rat) (q d : Int) (G : Cells) : Prop where
  run : RationalRun l
  all : Covers l q d G
  zero : mixed q G=0 → l.length≤G.length
  first : mixed q G=1 → l.length+1≤G.length ∧ ∀ z∈G,width q z≤2
  second : mixed q G=2 → l.length≤G.length ∧ ∀ z∈G,l.length+width q z≤G.length+2
  third : mixed q G=3 → l.length≤G.length+1

namespace Invoice

theorem base (n : q≠0) (d : Int) : Invoice [1] q d [[1]] := by
  refine ⟨.base,?_,by simp,by simp [mixed_base],by simp [mixed_base],by simp⟩
  intro x e
  obtain rfl:=List.mem_singleton.mp e
  exact base_show n d

theorem mono (F : Invoice l q d G) (u : Add l m 1)
    (h : Simple q z) (v : Shows m q d z) : Invoice m q d (z::G) := by
  have a:=u.bound
  have b:= (mixed_cons q G z).trans (by simp [h] : _=mixed q G)
  refine ⟨u.run,(F.all.mono u.sub).extend v,?_,?_,?_,?_⟩ <;> rw [b] <;> intro r
  · have:=F.zero r;rw [List.length_cons];omega
  · obtain ⟨w,k⟩:=F.first r
    refine ⟨by rw [List.length_cons];omega,?_⟩
    intro t j
    rcases List.mem_cons.mp j with rfl|s
    · unfold Simple at h;omega
    exact k _ s
  · obtain ⟨w,k⟩:=F.second r
    refine ⟨by rw [List.length_cons];omega,?_⟩
    intro t j
    rw [List.length_cons]
    rcases List.mem_cons.mp j with rfl|s
    · unfold Simple at h;omega
    have:=k _ s;omega
  have:=F.third r;rw [List.length_cons];omega

theorem next (F : Invoice l q d G)
    (hx : x∈G) (hy : y∈G) (e : Edge x y z a b)
    (h : ¬ Simple q z) (u : Add l m (paid q x y z a b).length)
    (v : Shows m q d z) : Invoice m q d (z::G) := by
  have c:=u.bound
  have v0 : 2≤width q z:=by unfold Simple at h;omega
  have b0:= (mixed_cons q G z).trans (by simp [h] : _=mixed q G+1)
  obtain ⟨s,A,_⟩:= e.price q
  refine ⟨u.run,(F.all.mono u.sub).extend v,?_,?_,?_,?_⟩ <;> rw [b0] <;> intro r
  · omega
  · have b1:mixed q G=0:=by omega
    have g:=F.zero b1
    have u1:=first_width b1 _ hx
    have u2:=first_width b1 _ hy
    refine ⟨by rw [List.length_cons];omega,?_⟩
    intro t j
    rcases List.mem_cons.mp j with rfl|p
    · omega
    have:=first_width b1 _ p;omega
  · obtain ⟨g,f⟩:=F.first (by omega)
    have u1:=f _ hx
    have u2:=f _ hy
    refine ⟨by rw [List.length_cons];omega,?_⟩
    intro t j
    rw [List.length_cons]
    rcases List.mem_cons.mp j with rfl|p
    · omega
    have:=f _ p;omega
  have a1:=(F.second (by omega)).2 _ hx
  rw [List.length_cons];omega

theorem exists_full (f : Formal G) (n : q≠0) (d : Int) : ∃ l, Invoice l q d G := by
  induction f with
  | base => exact ⟨_,base n d⟩
  | @step G x y z a b _ ix iy ha hb eq h0 ih =>
    obtain ⟨l,F⟩:=ih
    have e:Edge x y z a b:=⟨ha,hb,eq,h0⟩
    by_cases t: Simple q z
    · obtain ⟨m,u,v⟩:=e.simple F.run (F.all _ ix) (F.all _ iy) n t
      exact ⟨m,F.mono u t v⟩
    obtain ⟨m,u,v⟩:=e.pay F.run (F.all _ ix) (F.all _ iy) n
    exact ⟨m,F.next ix iy e t u v⟩

end Invoice

theorem project (f : Formal G) (n : q≠0) (d : Int) (u : mixed q G≤4) :
    Ready q d G (G.length + if mixed q G≤3 then 0 else 1) := by
  induction f with
  | base =>
    rw [mixed_base]
    obtain F:=Invoice.base n d
    exact ⟨_,F.run,.inl ⟨by simp,F.all⟩⟩
  | @step G x y z a b f ix iy ha hb eq h0 ih =>
    have e:Edge x y z a b:=⟨ha,hb,eq,h0⟩
    rw [mixed_cons] at u ⊢
    by_cases t: Simple q z
    · rw [ite_eq_left t,Nat.add_zero] at u ⊢
      apply ((ih u).simple n ix iy e t).mono
      rw [List.length_cons];omega
    rw [ite_eq_right t] at u ⊢
    obtain ⟨l,F⟩:=Invoice.exists_full f n d
    refine ⟨l,F.run,.inr ⟨?_,_,e.defer F.all ix iy t⟩⟩
    rw [List.length_cons]
    have p:=F.zero
    have a1:=(fun (x:mixed q G=1)=>(F.first x).1)
    have a2:=(fun (x:mixed q G=2)=>(F.second x).1)
    have a3:=F.third
    split <;> omega

#print axioms project
end
end Breakpoint.Project
