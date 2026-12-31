import QfOrder

/- Classes of nonzero evaluated components. A prospective partner excludes
   a class if none of its components can cancel that class. -/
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


theorem Edge.live (e : Edge x y z a b) (q : Int) :
    ∃ i,Active q z i := by
  obtain ⟨i,nz⟩:=e.nz
  exact ⟨i,i,rfl,nz⟩

theorem off_live (h : ¬Simple q x) (i : Int) :
    ∃ j, Active q x j ∧ j%q≠i%q := by
  apply Classical.byContradiction;intro bad
  apply h
  apply Simple.of_center (i:=i)
  intro j nz
  exact Classical.byContradiction fun ne=>bad ⟨j,⟨j,rfl,nz⟩,ne⟩

theorem from_know (u : Know [v] w) (w0 : w≠0) : DyadicEq w v := by
  obtain ⟨x,h,e⟩:=u.resolve_left w0
  rwa [List.mem_singleton.mp h] at e

theorem class_ne_zero (h : DyadicEq v w) (v0 : v≠0) : w≠0 := by
  intro e
  exact v0 (((show Know [] w from Or.inl e).of_class h).resolve_right (by simp))

theorem has_component (h : comp q d H i ≠ 0) : Active q H i :=
  Classical.byContradiction fun u=>h (comp_zero u d)

def Absent (q d : Int) (v : Rat) (Y : Poly) : Prop :=
  ∀ j,¬DyadicEq v (comp q d Y j)

theorem Absent.rel (h : Absent q d v Y) (e : DyadicEq v w) :
    Absent q d w Y := fun _ a=>h _ (e.trans a)

theorem abs_known (h : ¬Know l v) (k : Shows l q d Y) :
    Absent q d v Y := fun i a=>h ((k i).of_class a)

theorem abs_later (n : q≠0) (h : v≠0) (kv : Know l v)
    (sY : Simple q Y) (late : ¬Shows l q d Y) :
    Absent q d v Y := by
  intro j a
  exact late (Shows.of_one sY n (has_component (class_ne_zero a h)) (kv.of_class a.symm))

theorem Edge.off_eq (e : Edge x y z a b) (sz : Simple q z) (live : Active q z i)
    (nz : comp q d x j≠0) (off : j%q≠(i-a.s)%q) :
    DyadicEq (comp q d x j) (comp q d y (j+a.s-b.s)) := by
  have dead : ¬Active q z (j+a.s) := by
    intro w
    have c:=sub_congr (sz.eq w live) a.s
    rw [show j+a.s-a.s=j by omega] at c
    exact off c
  have can:=(e.component q d (j+a.s)).symm.trans (comp_zero dead d)
  rw [show j+a.s-a.s=j by omega] at can
  exact from_know (Know.undo_sum e.ca ((Know.of_mem List.mem_cons_self).scale e.cb) can) nz

theorem Edge.forced (e : Edge x y z a b) (sz : Simple q z) (live : Active q z i)
    (nz : comp q d x j≠0) (h : Absent q d (comp q d x j) y) :
    j%q=(i-a.s)%q :=
  Classical.byContradiction fun off=>h _ (e.off_eq sz live nz off)

def Excludes (q d : Int) (x y : Poly) :=
  ∀ i,Active q x i → Absent q d (comp q d x i) y

def Separated (q d : Int) (x : Poly) :=
  ∃ i j, comp q d x i≠0 ∧ comp q d x j≠0 ∧
    ¬DyadicEq (comp q d x i) (comp q d x j)

theorem Separated.no_self (s : Separated q d x) (n : q≠0) (e : Edge x x z a b)
    (sz : Simple q z) : False := by
  obtain ⟨i,j,ni,nj,diff⟩:=s
  obtain ⟨t,live⟩:=e.live q
  have k : Shows [comp q d x (t-a.s)] q d x :=
    e.repeated sz live (Know.of_mem List.mem_cons_self) n
  exact diff ((from_know (k i) ni).trans (from_know (k j) nj).symm)

theorem Separated.no_distinct (s : Separated q d x) (n : q≠0)
    (e : Edge x y z a b) (sz : Simple q z) (h : Excludes q d x y) : False := by
  obtain ⟨i,j,ni,nj,diff⟩:=s
  obtain ⟨t,live⟩:=e.live q
  have a:=e.forced sz live ni (h _ (has_component ni))
  have b:=e.forced sz live nj (h _ (has_component nj))
  exact diff (comp_eq n (a.trans b.symm) _ _)

#print axioms Separated.no_self
end
end Breakpoint.Project
