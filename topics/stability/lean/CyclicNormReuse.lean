import QfLast
import CyclicMonomial

/-!
Two simple exits of the same mixed parent. Agreement of the two component
centers determines the exact ratio of formal multipliers by off-center
cancellation. This takes place before evaluation at the displacement, so
specializing some components to zero does not affect the proof.
-/

namespace Breakpoint.Project
open RootThree
noncomputable section

variable {q d i i' j : Int} {J H T T' : Poly} {f g f' g' : Mon} {l : List Rat}

theorem norm_part_cancel (exit : Edge J H T f g)
    (simple : Simple q T) (live : Active q T i)
    (off : j%q ≠ (i-f.s)%q) :
    Poly.Equal (Poly.product [f] (part q J j) ++
      Poly.product [g] (part q H (j+f.s-g.s))) [] := by
  have dead : ¬ Active q T (j+f.s) := by
    intro z
    have u := sub_congr (simple.eq z live) f.s
    rw [show j+f.s-f.s=j by omega] at u
    exact off u
  intro n
  rw [Cyclic.single_product, Cyclic.single_product]
  change Poly.coeff (scaleP f (part q J j) ++ scaleP g (part q H (j+f.s-g.s))) n = 0
  rw [pcoeff_append, pcoeff_scale, pcoeff_scale, part_coeff, part_coeff]
  have x : (n-f.s)%q=j%q ↔ n%q=(j+f.s)%q := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show n-f.s-j=n-(j+f.s) by omega]
  have y : (n-g.s)%q=(j+f.s-g.s)%q ↔ n%q=(j+f.s)%q := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show n-g.s-(j+f.s-g.s)=n-(j+f.s) by omega]
  simp only [x,y]
  split
  · rename_i h
    rw [← exit.coeff]
    exact Classical.byContradiction (fun z => dead ⟨n,h,z⟩)
  · rw [Rat.mul_zero, Rat.mul_zero, Rat.zero_add]

/-- Mixedness of J supplies one nonzero off-center component, so both exits
must use the same relative monomial. There are no hypotheses on H. -/
theorem norm_relative (first : Edge J H T f g) (second : Edge J H T' f' g')
    (mix : ¬ Simple q J) (s : Simple q T) (s' : Simple q T')
    (live : Active q T i) (live' : Active q T' i')
    (cj : (i-f.s)%q=(i'-f'.s)%q) (ch : (i-g.s)%q=(i'-g'.s)%q) :
    f*g' = f'*g := by
  have ex : ∃ j, Poly.coeff J j ≠ 0 ∧ j%q ≠ (i-f.s)%q := by
    apply Classical.byContradiction
    intro no
    apply mix
    apply Simple.of_center (i := i-f.s)
    intro j h
    exact Classical.byContradiction (fun a => no ⟨j,h,a⟩)
  obtain ⟨j,nj,off⟩ := ex
  have nc : ¬ Poly.Equal (part q J j) [] := by
    intro z
    have e := z j
    rw [part_coeff, ite_eq_left rfl] at e
    exact nj e
  have pos : (j+f.s-g.s)%q=(j+f'.s-g'.s)%q := by
    have dif : ((i-g.s)-(i-f.s))%q = ((i'-g'.s)-(i'-f'.s))%q := by
      rw [Int.sub_emod, Int.sub_emod (i'-g'.s), cj, ch]
    have a := add_congr dif j
    rw [show i-g.s-(i-f.s)+j=j+f.s-g.s by omega,
        show i'-g'.s-(i'-f'.s)+j=j+f'.s-g'.s by omega] at a
    exact a
  have parts : part q H (j+f.s-g.s) = part q H (j+f'.s-g'.s) := by
    unfold part
    rw [pos]
  have e := norm_part_cancel first s live off
  have e' := norm_part_cancel second s' live' (j := j) (by rw [← cj]; exact off)
  rw [← parts] at e'
  exact Cyclic.monomial_relative_cancel nc first.ca.unit.ne second.cb.unit.ne e e'

/-- Once the relative monomial agrees, aligning either one of the input
centers suffices. No nonzero hypothesis on evaluated components is used. -/
theorem norm_comp_of_relative (n : q ≠ 0) (d : Int)
    (first : Edge J H T f g) (second : Edge J H T' f' g')
    (ratio : f*g' = f'*g) (cj : (i-f.s)%q=(i'-f'.s)%q) :
    DyadicEq (comp q d T i) (comp q d T' i') := by
  have er : f.r*g'.r = f'.r*g.r := congrArg Mon.r ratio
  have es : f.s+g'.s = f'.s+g.s := congrArg Mon.s ratio
  have centers := add_congr cj f.s
  rw [show i-f.s+f.s=i by omega] at centers
  have scaled : f'.r*comp q d T (i'-f'.s+f.s) = f.r*comp q d T' i' := by
    rw [first.component, second.component, show i'-f'.s+f.s-f.s=i'-f'.s by omega,
      show i'-f'.s+f.s-g.s=i'-g'.s by omega]
    grind only
  exact (comp_eq n centers d T).trans
    ((DyadicEq.symm ⟨_,second.ca,rfl⟩).trans ⟨_,first.ca,scaled⟩)

/-- Reuse criterion for two live simple exits with the same J and H centers. -/
theorem norm_same_centers (n : q ≠ 0) (d : Int)
    (first : Edge J H T f g) (second : Edge J H T' f' g')
    (mix : ¬ Simple q J) (s : Simple q T) (s' : Simple q T')
    (live : Active q T i) (live' : Active q T' i')
    (cj : (i-f.s)%q=(i'-f'.s)%q) (ch : (i-g.s)%q=(i'-g'.s)%q) :
    DyadicEq (comp q d T i) (comp q d T' i') :=
  norm_comp_of_relative n d first second
    (norm_relative first second mix s s' live live' cj ch) cj

/-- A known output component supplies all components of the other exit for free. -/
theorem norm_reuse (n : q ≠ 0)
    (first : Edge J H T f g) (second : Edge J H T' f' g')
    (mix : ¬ Simple q J) (s : Simple q T) (s' : Simple q T')
    (live : Active q T i) (live' : Active q T' i')
    (cj : (i-f.s)%q=(i'-f'.s)%q) (ch : (i-g.s)%q=(i'-g'.s)%q)
    (known : Know l (comp q d T i)) : Shows l q d T' :=
  Shows.of_one s' n live' (known.of_class
    (norm_same_centers n d first second mix s s' live live' cj ch).symm)

end
end Breakpoint.Project

#print axioms Breakpoint.Project.norm_part_cancel
#print axioms Breakpoint.Project.norm_relative
#print axioms Breakpoint.Project.norm_comp_of_relative
#print axioms Breakpoint.Project.norm_same_centers
#print axioms Breakpoint.Project.norm_reuse
