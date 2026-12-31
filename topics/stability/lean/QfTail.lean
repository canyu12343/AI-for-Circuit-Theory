import CyclicCoarse
import CyclicNormReuse
import CyclicNorm

/- A chronological homogeneous suffix. The list of older labels can be
   permuted or enlarged as long as both parent membership checks hold. -/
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

def SameG (F G : Cells) : Prop := ∀ a, a∈F ↔ a∈G

theorem SameG.sub (e : SameG F G) : F⊆G := fun _ h=>(e _).mp h
theorem SameG.sym (e : SameG F G) : SameG G F := fun x=>(e x).symm
theorem SameG.cons (e : SameG F G) (a : Poly) : SameG (a::F) (a::G) :=
  fun x=>by simp only [List.mem_cons,e x]
theorem SameG.app (e : SameG F G) (R : Cells) : SameG (R++F) (R++G) :=
  fun x=>by simp only [List.mem_append,e x]
theorem SameG.swap (G : Cells) (x y : Poly) : SameG (x::y::G) (y::x::G) :=
  fun z=>by simp only [List.mem_cons];grind
theorem SameG.swap2 (G : Cells) (x y z : Poly) :
    SameG (x::y::z::G) (y::z::x::G) :=
  fun u=>by simp only [List.mem_cons];grind

def Born (G : Cells) (z : Poly) : Prop :=
  ∃ x∈G,∃ y∈G,∃ a b,Edge x y z a b

theorem Born.mono (h : Born F z) (s : F⊆G) : Born G z := by
  obtain ⟨x,ix,y,iy,a,b,e⟩:=h
  exact ⟨x,s ix,y,s iy,a,b,e⟩

theorem Born.formal (h : Born G z) (p : Formal G) : Formal (z::G) := by
  obtain ⟨_,ix,_,iy,_,_,e⟩:=h
  exact .step p ix iy e.ca e.cb e.eq e.nz

theorem Born.pending (h : Born G z) (p : Covers l q d G) (m : ¬Simple q z) :
    Pending l q d (z::G) z := by
  obtain ⟨_,ix,_,iy,_,_,e⟩:=h
  exact e.defer p ix iy m

theorem Born.simple (h : Born G z) (r : RationalRun l)
    (p : Covers l q d G) (n : q≠0) (s : Simple q z) :
    ∃ m,Add l m 1 ∧ Shows m q d z := by
  obtain ⟨_,ix,_,iy,_,_,e⟩:=h
  exact e.simple r (p _ ix) (p _ iy) n s

theorem Born.split (u : Born (H::G) z) :
    Born G z ∨ ∃ y∈H::G,∃ a b,Edge H y z a b := by
  obtain ⟨x,ix,y,iy,a,b,e⟩:=u
  rcases List.mem_cons.mp ix with rfl|ix'
  · exact .inr ⟨_,iy,_,_,e⟩
  rcases List.mem_cons.mp iy with rfl|iy'
  · exact .inr ⟨_,List.mem_cons_of_mem _ ix',_,_,e.flip⟩
  exact .inl ⟨_,ix',_,iy',_,_,e⟩

inductive Tail (q : Int) : Cells → Cells → Prop
 | nil {G : Cells} : Tail q G []
 | step {G : Cells} {z : Poly} {L : Cells} (h : Born G z) (s : Simple q z) (rest : Tail q (z::G) L) :
      Tail q G (z::L)

theorem Tail.mono (h : Tail q F L) (sub : F⊆G) : Tail q G L := by
  induction h generalizing G with
  | nil => exact .nil
  | step u s _ ih => exact .step (u.mono sub) s (ih (List.cons_subset_cons _ sub))

theorem Tail.simplicity (h : Tail q F L) : ∀ z∈L, Simple q z := by
  induction h with
  | nil => simp
  | step _ s _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact s
    exact ih _ m

def Done (q d : Int) (G : Cells) (k : Nat) :=
  ∃ l, RationalRun l ∧ l.length≤k ∧ ∀ x∈G,Simple q x → Shows l q d x

theorem Done.mono (h : Done q d G k) (sub : F⊆G) (le : k≤bgt) : Done q d F bgt := by
  obtain ⟨l,r,len,cov⟩:=h
  exact ⟨_,r,Nat.le_trans len le,fun _ a=>cov _ (sub a)⟩

/-- Move the first simple gate to the front of the accumulated list. -/
theorem reassoc (L G : Cells) (z : Poly) : SameG ((z::L)++G) (L++(z::G)) :=
  fun x=>by simp only [List.mem_append,List.mem_cons];grind

theorem Done.prev (h : Done q d (L++(z::G)) (k+1+L.length)) :
    Done q d ((z::L)++G) (k+(z::L).length) :=
  h.mono (reassoc _ _ _).sub (by rw [List.length_cons];omega)

theorem Tail.ready (u : Tail q G L) (n : q≠0) (h : Ready q d G k) :
    Done q d (L++G) (k+L.length) := by
  induction u generalizing k with
  | nil => simpa [Done] using h.outputs
  | step e s _ ih =>
    obtain ⟨_,a,_,b,_,_,t⟩:=e
    exact (ih (h.simple n a b t s)).prev

theorem Tail.full (u : Tail q G L) (n : q≠0) (r : RationalRun l)
    (p : Covers l q d G) (len : l.length≤k) :
    Done q d (L++G) (k+L.length) := u.ready n ⟨_,r,.inl ⟨len,p⟩⟩

/-- An already available class anywhere in a homogeneous suffix saves one. -/
theorem Tail.skip (u : Tail q G L) (n : q≠0) (r : RationalRun l)
    (c : Covers l q d G) (hit : z∈L) (available : Shows l q d z) :
    Done q d (L++G) (l.length+L.length-1) := by
  induction u generalizing l with
  | nil => simp at hit
  | @step G x L b s t ih =>
    rcases List.mem_cons.mp hit with rfl|look
    · exact (t.full n r (c.extend available) (Nat.le_refl _)).mono
        (reassoc _ _ _).sub (by rw [List.length_cons];omega)
    obtain ⟨m,j,v⟩:=b.simple r c n s
    have w:=ih j.run ((c.mono j.sub).extend v) look (available.mono j.sub)
    exact w.mono (reassoc _ _ _).sub (by rw [List.length_cons];have:=j.bound;omega)

theorem Tail.late (u : Tail q G L) (n : q≠0) (r : RationalRun l)
    (c : Covers l q d G) (len : l.length≤k+1)
    (fail : ¬ Done q d (L++G) (k+L.length)) :
    ∀ z∈L, ¬Shows l q d z := by
  intro z h a
  exact fail ((u.skip n r c h a).mono (List.Subset.refl _) (by omega))

theorem Tail.pass (u : Tail q G L) (n : q≠0)
    (h : Born G z) (mix : ¬Simple q z) (r : RationalRun l) (c : Covers l q d G)
    (len : l.length≤k) :
    Done q d (L++(z::G)) (k+1+L.length) := by
  exact (u.mono (List.subset_cons_of_subset _ (List.Subset.refl _))).ready n
    ⟨l,r,.inr ⟨by omega,_,h.pending c mix⟩⟩

#print axioms Tail.late
end
end Breakpoint.Project
