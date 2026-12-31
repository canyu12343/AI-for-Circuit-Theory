import QfApart
import CyclicInvoice

/- An exit using the last two mixed gates. A fresh component fixes the
   center of J. One off-center match fixes the center of H as well. -/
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


structure Clear (q d : Int) (H : Poly) : Prop where
  mixed : ¬Simple q H
  nz : ∀ i,Active q H i → comp q d H i≠0
  inj : ∀ i j, Active q H i → Active q H j →
    DyadicEq (comp q d H i) (comp q d H j) → i % q = j % q

theorem InvoiceFull.clear (h : InvoiceFull l q d G X Y H a b) : Clear q d H :=
  ⟨by unfold Simple;have:=h.many;omega,fun i z e=>h.fresh i z (.inl e),h.inj⟩

theorem Clear.sep (h : Clear q d H) : Separated q d H := by
  obtain ⟨i,hi,_⟩:=off_live h.mixed 0
  obtain ⟨j,hj,ne⟩:=off_live h.mixed i
  exact ⟨j,i,h.nz _ hj,h.nz _ hi,fun e=>ne (h.inj _ _ hj hi e)⟩

structure Joint (q d : Int) (H J T : Poly) (f g : Mon) (i : Int) : Prop where
  clear : Clear q d H
  mix : ¬Simple q J
  exit : Edge J H T f g
  live : Active q T i
  simple : Simple q T
  nz : comp q d J (i-f.s)≠0
  fresh : Absent q d (comp q d J (i-f.s)) H

namespace Joint
variable (h : Joint q d H J T f g i)
include h

theorem back :
    ∃ u,Active q H u ∧ (u+g.s-f.s)%q≠(i-f.s)%q ∧
      DyadicEq (comp q d H u) (comp q d J (u+g.s-f.s)) := by
  obtain ⟨u,hu,o⟩:=off_live h.clear.mixed (i-g.s)
  refine ⟨u,hu,?_,h.exit.flip.off_eq h.simple h.live (h.clear.nz _ hu) o⟩
  intro k
  have r:=sub_congr (add_congr k f.s) g.s
  rw [show u+g.s-f.s+f.s-g.s=u by omega,show i-f.s+f.s-g.s=i-g.s by omega] at r
  exact o r

theorem separated : Separated q d J := by
  obtain ⟨u,hu,_,e⟩:=h.back
  exact ⟨_,_,h.nz,class_ne_zero e (h.clear.nz _ hu),fun z=>h.fresh _ (z.trans e.symm)⟩

theorem no_old (exit : Edge J Y U a b) (sU : Simple q U)
    (oldH : Excludes q d H Y) (oldS : Absent q d (comp q d J (i-f.s)) Y) : False := by
  obtain ⟨j,hj⟩:=exit.live q
  obtain ⟨u,hu,o,e⟩:=h.back
  exact o ((exit.forced sU hj (class_ne_zero e (h.clear.nz _ hu)) ((oldH _ hu).rel e)).trans
    (exit.forced sU hj h.nz oldS).symm)

theorem reuse (n : q≠0) (exit : Edge J H U a b) (sU : Simple q U)
    (avail : Shows l q d T) : Shows l q d U := by
  obtain ⟨j,hj⟩:=exit.live q
  have cj:=exit.forced sU hj h.nz h.fresh
  obtain ⟨u,hu,off,e⟩:=h.back
  have r:=exit.off_eq sU hj (class_ne_zero e (h.clear.nz _ hu))
    (fun z=>off (z.trans cj.symm))
  have z:=e.trans r
  have eq:=h.clear.inj _ _ hu (has_component (class_ne_zero z (h.clear.nz _ hu))) z
  have ch : (i-g.s)%q=(j-b.s)%q := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at cj eq ⊢
    rw [show i-g.s-(j-b.s) = (i-f.s-(j-a.s))+(u-(u+g.s-f.s+a.s-b.s)) by omega,
      Int.add_emod,cj,eq,Int.zero_add,Int.zero_emod]
  exact norm_reuse n h.exit exit h.mix h.simple sU h.live hj cj ch (avail _)
end Joint

#print axioms Joint.reuse
end
end Breakpoint.Project
