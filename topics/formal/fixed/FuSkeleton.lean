import FuTree
import FtNet

namespace Fixed.Build
open Ratios Four.Power Probes

/-- Concrete witnesses use the same initial trees as the lower bound.
    Both child counts follow from the floor/ceiling rule and the total. -/
inductive Made (cap : Int) : Nat → Probes.Tree → Prop
  | leaf {d : Nat} (one : 1≤cap) : Made cap d .one
  | fork {d : Nat} {l r : Probes.Tree} {z : Int}
      (left : Made cap d l) (right : Made cap d r)
      (half : l.leaves=(l.leaves+r.leaves)/2)
      (op : RealGate l.value r.value z) (small : z ≤ cap) :
      Made cap (d+1) (.fork z l r)

namespace Made
variable {n d : Nat} {cap x : Int} {t : Probes.Tree}

theorem built (m : Made cap d t) : t.built := by
  induction m with
  | leaf => trivial
  | fork _ _ _ op _ ih jh => exact ⟨ih,jh,op.gate⟩

theorem bounded (m : Made cap d t) (u : t.uses x) : Odd x ∧ x ≤ cap := by
  induction m with
  | leaf h =>
    change x=1 at u
    exact u.symm ▸ (show Odd 1 ∧ 1 ≤ cap from ⟨Odd.one,h⟩)
  | fork _ _ _ op small ih jh =>
    rcases u with rfl|u|u
    · exact ⟨op.out,small⟩
    · exact ih u
    exact jh u

theorem pack (h : TreeBelow cap n d x) :
    ∃ t : Probes.Tree, Made cap d t ∧ t.leaves=n ∧ t.value=x := by
  induction h with
  | leaf h => exact ⟨.one,.leaf h,rfl,rfl⟩
  | @fork n d x y z two _ _ op small ih jh =>
    obtain ⟨a,ha,na,ea⟩ := ih
    obtain ⟨b,hb,nb,eb⟩ := jh
    have half : a.leaves=(a.leaves+b.leaves)/2 := by omega
    exact ⟨.fork z a b,.fork ha hb half (by rw [ea,eb];exact op) small,
      by rw [Probes.Tree.leaves];omega,rfl⟩

theorem roots : ∃ t : Fin 7 → Probes.Tree, ∀ j : Fin 7,
    Made (name j.val).value (height (name j.val)) (t j) ∧
    (t j).leaves=(name j.val).need ∧ (t j).value=(name j.val).value :=
  Classical.axiomOfChoice (fun j : Fin 7 => pack (label_tree (name j.val)))

theorem guard_halves : ∃ l r : Probes.Tree,
    Made guardOdd 4 l ∧ Made guardOdd 4 r ∧ l.leaves=16 ∧ r.leaves=16 ∧
    RealGate l.value r.value guardOdd := by
  obtain ⟨t,h,n,v⟩ := pack guard_tree
  cases h with
  | leaf => simp [Probes.Tree.leaves] at n
  | @fork _ l r z left right half op _ =>
    change l.leaves+r.leaves=32 at n
    change z=guardOdd at v
    exact ⟨l,r,left,right,by omega,by omega,v ▸ op⟩

#print axioms roots
#print axioms guard_halves
end Made
end Fixed.Build
