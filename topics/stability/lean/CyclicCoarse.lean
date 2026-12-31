import QfTransfer
import CyclicPair

/-!
Coarsening preserves all four mixed cells in a failed transfer. In
particular, no two-position cell can collapse upon halving the modulus
when the displacement is even. The width lemmas use only the formal DAG.
-/

namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section

variable {q t : Int} {G : Cells} {x y : Poly}

def Spread (q : Int) (G : Cells) : Prop :=
  ∀ H ∈ G, width q H = 2 → PairSep q H

private theorem coarsen_grade {i j : Int} (div : t ∣ q) (e : i%q = j%q) :
    i%t = j%t := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at e ⊢
  exact Int.emod_eq_zero_of_dvd (Int.dvd_trans div (Int.dvd_of_emod_eq_zero e))

theorem simple_coarsen (div : t ∣ q) (s : Simple q x) : Simple t x := by
  by_cases h : nonzero x
  · obtain ⟨i,hi⟩ := h
    apply Simple.of_center (i := i)
    intro j hj
    exact coarsen_grade div (s.eq ⟨j,rfl,hj⟩ ⟨i,rfl,hi⟩)
  apply Simple.of_center (i := 0)
  intro j hj
  exact False.elim (h ⟨j,hj⟩)

/-- No cell can lose mixedness if the total mixed count is unchanged.
Repeated entries of the list are allowed. -/
theorem coarsen_mixed (div : t ∣ q) (G : Cells) :
    mixed t G ≤ mixed q G ∧
    (mixed t G = mixed q G → ∀ H ∈ G, Simple t H → Simple q H) := by
  induction G with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons z G ih =>
    obtain ⟨le,back⟩ := ih
    rw [mixed_cons,mixed_cons]
    have step : (if Simple t z then 0 else 1 : Nat) ≤
        (if Simple q z then 0 else 1 : Nat) := by
      by_cases s : Simple q z
      · rw [ite_eq_left s, ite_eq_left (simple_coarsen div s)]
        exact Nat.le_refl _
      · rw [ite_eq_right s]
        split <;> omega
    refine ⟨Nat.add_le_add le step,?_⟩
    intro eq H mem sh
    rcases List.mem_cons.mp mem with rfl|m
    · apply Classical.byContradiction
      intro no
      rw [ite_eq_left sh, ite_eq_right no] at eq
      omega
    exact back (by omega) H m sh

private theorem coarse_pair_simple {u v : Int}
    (div : t ∣ q) (w : width q x = 2) (hu : Active q x u) (hv : Active q x v)
    (ne : u%q ≠ v%q) (coinc : u%t = v%t) : Simple t x := by
  have distinct : [u%q,v%q].Nodup := by simp [ne]
  have sub : [u%q,v%q] ⊆ support q x := by
    intro r h
    simp at h
    rcases h with rfl|rfl
    · exact mem_res.mpr hu
    · exact mem_res.mpr hv
  have back : support q x ⊆ [u%q,v%q] :=
    QfSupport.sameSizeReverse distinct sub (Nat.le_of_eq w)
  apply Simple.of_center (i := u)
  intro j hj
  have a := back (mem_res.mpr (show Active q x j from ⟨j,rfl,hj⟩))
  rcases List.mem_cons.mp a with p|p
  · exact coarsen_grade div p
  exact (coarsen_grade div (List.mem_singleton.mp p)).trans coinc.symm

/-- If doubling identifies two distinct residues, the modulus is even,
and those residues already coincide modulo its signed half. -/
private theorem coarse_half {u v : Int} (ne : u%q ≠ v%q)
    (same : (2*u)%q=(2*v)%q) : ∃ t : Int, q=t*2 ∧ u%t=v%t := by
  have d : q ∣ 2*(u-v) := by
    rw [Int.mul_sub]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp same)
  have two : 2 ∣ q := by
    obtain ⟨m,hm⟩ := d
    by_cases hq : q%2=0
    · exact Int.dvd_of_emod_eq_zero hq
    have z : q*m%2=0 := by rw [← hm]; omega
    rw [Int.mul_emod, show q%2=1 by omega] at z
    have hm2 : m%2=0 := by omega
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero hm2
    apply False.elim
    apply ne
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨k,Int.eq_of_mul_eq_mul_left (a := 2) (by decide) ?_⟩
    rw [hm,hk,Int.mul_left_comm q]
  obtain ⟨t,qt⟩ := two
  refine ⟨t,qt.trans (Int.mul_comm _ _),?_⟩
  rw [qt] at d
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (Int.dvd_of_mul_dvd_mul_left (by decide) d))

variable {W : List PolyZ} {N N' : Nat} {A B : PolyZ → Int}

/-- An obstruction to transfer across an even displacement separates
the doubles of the two occupied positions of every width-two cell. -/
theorem spread_of_failure (h : Valid W N A) (v : Valid W N' B)
    (f : Formal G) (len : G.length ≤ W.length+4+1)
    (outs : ∀ p ∈ W, lifted p N q ∈ G) (n : q ≠ 0)
    (even : (2:Int) ∣ (N':Int)-(N:Int)) (fail : ¬demand W B 4) :
    Spread q G := by
  intro H mem w i j hi hj ne same
  obtain ⟨t,qt,coinc⟩ := coarse_half ne same
  have nt : t ≠ 0 := by omega
  have div : t ∣ q := ⟨2,qt⟩
  obtain ⟨d,hd⟩ := even
  have out₁ : ∀ p ∈ W, lifted p N (q*1) ∈ G := by simpa using outs
  have out₂ : ∀ p ∈ W, lifted p N (t*2) ∈ G := by rw [← qt]; exact outs
  have m₁ := (obstruction (d := (N':Int)-(N:Int)) h v f len out₁ n (by omega) fail).1
  have m₂ := (obstruction (d := d) h v f len out₂ nt (by omega) fail).1
  have coarse := coarse_pair_simple div w hi hj ne coinc
  have fine := (coarsen_mixed div G).2 (m₂.trans m₁.symm) H mem coarse
  exact ne (fine.eq hi hj)

/-- Before the second mixed cell is created all widths are at most two. -/
theorem width_at_one (f : Formal G) (h : mixed q G ≤ 1)
    (hx : x ∈ G) : width q x ≤ 2 := by
  induction f with
  | base =>
    have a := first_width (mixed_base q) x hx
    omega
  | @step G u v z a b _ iu iv ha hb eq nz ih =>
    rw [mixed_cons] at h
    rcases List.mem_cons.mp hx with rfl|p
    · by_cases s : Simple q x
      · unfold Simple at s
        omega
      rw [ite_eq_right s] at h
      have zero : mixed q G=0 := by omega
      have wu := first_width zero u iu
      have wv := first_width zero v iv
      have edge : Edge u v x a b := ⟨ha,hb,eq,nz⟩
      have price := (edge.price q).1
      omega
    exact ih (by split at h <;> omega) p

/-- In a formal run with at most two mixed cells, only the second one
can occupy at least three positions. -/
theorem wide_unique (f : Formal G) (h : mixed q G ≤ 2)
    (hx : x ∈ G) (hy : y ∈ G) (wx : 3 ≤ width q x) (wy : 3 ≤ width q y) :
    x = y := by
  induction f with
  | base =>
    have a := first_width (mixed_base q) x hx
    omega
  | @step G u v z a b prev _ _ _ _ _ _ ih =>
    rw [mixed_cons] at h
    have earlier : 3 ≤ width q z → mixed q G ≤ 1 := by
      intro s
      rw [ite_eq_right (show ¬Simple q z by unfold Simple; omega)] at h
      omega
    rcases List.mem_cons.mp hx with h₁|h₁ <;> rcases List.mem_cons.mp hy with h₂|h₂
    · exact h₁.trans h₂.symm
    · have a := width_at_one prev (earlier (h₁ ▸ wx)) h₂
      omega
    · have a := width_at_one prev (earlier (h₂ ▸ wy)) h₁
      omega
    exact ih (by split at h <;> omega) h₁ h₂

end
end Breakpoint.Project

#print axioms Breakpoint.Project.simple_coarsen
#print axioms Breakpoint.Project.coarsen_mixed
#print axioms Breakpoint.Project.spread_of_failure
#print axioms Breakpoint.Project.width_at_one
#print axioms Breakpoint.Project.wide_unique
