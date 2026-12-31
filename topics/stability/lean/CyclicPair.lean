import QfLast

/-!
Two-position geometry for the last two mixed gates. All positions are
defined by exact nonzero Laurent coefficients before specialization.
-/

namespace Breakpoint.Project
open RootThree
noncomputable section

/-- Doubling is injective on the occupied residues. -/
def PairSep (q : Int) (H : Poly) : Prop :=
  ∀ u v : Int, Active q H u → Active q H v → u%q ≠ v%q → (2*u)%q ≠ (2*v)%q

variable {q i x y z : Int} {H W J T : Poly} {c e f g : Mon}

private theorem pair_diff_ne {u v : Int} (h : x%q ≠ y%q) (s : u-v=x-y) :
    u%q ≠ v%q := by
  intro bad
  apply h
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at bad ⊢
  rwa [s] at bad

private theorem pair_exclude (w : width q H ≤ 2)
    (hx : Active q H x) (hy : Active q H y)
    (xy : x%q ≠ y%q) (zx : z%q ≠ x%q) (zy : z%q ≠ y%q) :
    ¬ Active q H z := by
  intro hz
  have n : [z%q,x%q,y%q].Nodup := by simp [zx,zy,xy]
  have sub : [z%q,x%q,y%q] ⊆ support q H := by
    intro r h
    simp at h
    rcases h with rfl | rfl | rfl
    · exact mem_res.mpr hz
    · exact mem_res.mpr hx
    · exact mem_res.mpr hy
  have t := n.length_le_of_subset sub
  change 3 ≤ width q H at t
  omega

/-- With two separated positions x and y, the reflection of x about y is absent. -/
theorem PairSep.mirror (sep : PairSep q H) (w : width q H ≤ 2)
    (hx : Active q H x) (hy : Active q H y) (xy : x%q ≠ y%q) :
    ¬ Active q H (y+(y-x)) :=
  pair_exclude w hx hy xy
    (pair_diff_ne (sep _ _ hx hy xy).symm (by omega))
    (pair_diff_ne xy.symm (by omega))

/-- A live input facing an absent output must meet a live partner.
This argument uses an exact nonzero coefficient of the input. -/
theorem pair_off (gate : Edge H W J c e) (dead : ¬ Active q J i)
    (left : Active q H (i-c.s)) : Active q W (i-e.s) := by
  obtain ⟨u,hu,nu⟩ := left
  have a := add_congr hu c.s
  rw [show i-c.s+c.s=i by omega] at a
  have d : ¬ Active q J (u+c.s) := fun t => dead ((act_congr a).mp t)
  refine ⟨_,?_,gate.off_nonzero d nu⟩
  rw [show u+(c.s-e.s)=u+c.s-e.s by omega]
  exact sub_congr a e.s

theorem pair_lone (gate : Edge H W J c e) (left : Active q H (i-c.s))
    (right : ¬ Active q W (i-e.s)) : Active q J i :=
  Classical.byContradiction (fun dead => right (pair_off gate dead left))

/-- A direct joint exit must use the same H position as the path through J.
Otherwise the opposite unmatched positions force three distinct W grades. -/
theorem pair_joint (birth : Edge H W J c e) (exit : Edge J H T f g)
    (live : Active q T i) (simple : Simple q T)
    (wh : width q H = 2) (ww : width q W ≤ 2) (sep : PairSep q H)
    (left : Active q H (i-f.s-c.s)) (other : Active q W (i-f.s-e.s))
    (right : Active q H (i-g.s)) :
    (i-f.s-c.s)%q = (i-g.s)%q := by
  apply Classical.byContradiction
  intro ne
  let x := i-f.s-c.s
  let y := i-g.s
  let j := i+(y-x)
  let k := i+(x-y)
  have doubled := sep _ _ left right ne
  have dj : ¬ Active q T j := by
    intro hj
    exact pair_diff_ne ne (by omega) (simple.eq live hj)
  have dk : ¬ Active q T k := by
    intro hk
    exact pair_diff_ne ne (by omega) (simple.eq hk live)
  have wj : Active q W (j-f.s-e.s) := by
    have lone : ¬ Active q H (j-g.s) := by
      rw [show j-g.s=y+(y-x) by omega]
      exact sep.mirror (Nat.le_of_eq wh) left right ne
    have dead : ¬ Active q J (j-f.s) := fun h => lone (pair_off exit dj h)
    apply pair_off birth dead
    rw [show j-f.s-c.s=i-g.s by omega]
    exact right
  have wk : Active q W (k-f.s-e.s) := by
    have lone : ¬ Active q H (k-f.s-c.s) := by
      rw [show k-f.s-c.s=x+(x-y) by omega]
      exact sep.mirror (Nat.le_of_eq wh) right left (Ne.symm ne)
    have act : Active q H (k-g.s) := by
      rw [show k-g.s=i-f.s-c.s by omega]
      exact left
    exact (birth.source (pair_off exit.flip dk act)).resolve_left lone
  exact pair_exclude ww other wj
    (pair_diff_ne ne (by omega)) (pair_diff_ne ne (by omega))
    (pair_diff_ne doubled (by omega)) wk

/-- A concrete unmatched position. The center of the second copy feeds
the first copy alone at j=i+c.s-e.s. Its formal activity survives even
when this component evaluates to zero at displacement d. -/
theorem pair_single_exact (d : Int) (birth : Edge H H J c e)
    (wh : width q H = 2) (sep : PairSep q H)
    (left : Active q H (i-c.s)) (right : Active q H (i-e.s))
    (ne : (i-c.s)%q ≠ (i-e.s)%q) :
    (i+c.s-e.s)%q ≠ i%q ∧ Active q J (i+c.s-e.s) ∧
    DyadicEq (comp q d J (i+c.s-e.s)) (comp q d H (i-e.s)) := by
  have u : i+c.s-e.s-c.s=i-e.s := by omega
  have lone : ¬ Active q H (i+c.s-e.s-e.s) := by
    rw [show i+c.s-e.s-e.s=(i-e.s)+((i-e.s)-(i-c.s)) by omega]
    exact sep.mirror (Nat.le_of_eq wh) left right ne
  refine ⟨pair_diff_ne ne.symm (by omega),pair_lone birth (by rw [u]; exact right) lone,
    c.r,birth.ca,?_⟩
  rw [birth.component, comp_zero lone, u, Rat.mul_zero, Rat.add_zero]

/-- Existential form for use by the exit scheduler. -/
theorem pair_single (d : Int) (birth : Edge H H J c e)
    (wh : width q H = 2) (sep : PairSep q H)
    (left : Active q H (i-c.s)) (right : Active q H (i-e.s))
    (ne : (i-c.s)%q ≠ (i-e.s)%q) :
    ∃ j t : Int, j%q ≠ i%q ∧ Active q H t ∧
      DyadicEq (comp q d J j) (comp q d H t) := by
  obtain ⟨off,_,eq⟩ := pair_single_exact d birth wh sep left right ne
  exact ⟨_,_,off,right,eq⟩

end
end Breakpoint.Project

#print axioms Breakpoint.Project.PairSep.mirror
#print axioms Breakpoint.Project.pair_off
#print axioms Breakpoint.Project.pair_lone
#print axioms Breakpoint.Project.pair_joint
#print axioms Breakpoint.Project.pair_single_exact
#print axioms Breakpoint.Project.pair_single
