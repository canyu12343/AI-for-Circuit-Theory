import QfCharge

/-!
A third mixed cell whose projection must cost the full budget.
The support is defined before evaluation. Freshness and injectivity concern
the evaluated components at the requested displacement.
-/
namespace Breakpoint.Project
open RootThree
noncomputable section
set_option Elab.async false

variable {q d i : Int} {X Y H : Poly} {a b : Mon} {G : Cells} {l : List Rat}

/-- Pay for every active residue except one. The conclusion holds for
    arbitrary representatives, including those outside the support list. -/
theorem Edge.leave_one (e : Edge X Y H a b) (r : RationalRun l)
    (x : Shows l q d X) (y : Shows l q d Y) (n : q ≠ 0) (hi : Active q H i) :
    ∃ m, Add l m (width q H - 1) ∧
      ∀ j, j % q ≠ i % q → Know m (comp q d H j) := by
  obtain ⟨m, add, got⟩ := e.few r x y ((support q H).erase (i % q))
  rw [List.length_erase_of_mem (mem_res.mpr hi)] at add
  refine ⟨m, add, ?_⟩
  intro j ne
  by_cases hj : Active q H j
  · have mem := (List.mem_erase_of_ne ne).mpr (mem_res.mpr hj)
    exact (got _ mem).shift n (Int.emod_emod _ _)
  exact .inl (comp_zero hj _)

/-- One known representative supplies its entire residue class. -/
theorem Shows.restore (n : q ≠ 0)
    (rest : ∀ j, j % q ≠ i % q → Know l (comp q d H j))
    (k : Know l (comp q d H i)) : Shows l q d H := by
  intro j
  by_cases eq : j % q = i % q
  · exact k.shift n eq.symm
  exact rest _ eq

/-- Saturation at a third mixed cell, including exact coincidence of
    the translated parent supports with the output support. -/
structure InvoiceFull (l : List Rat) (q d : Int) (G : Cells)
    (X Y H : Poly) (a b : Mon) : Prop where
  budget : l.length + width q H = G.length + 2
  wx : width q X = width q H
  wy : width q Y = width q H
  fresh : ∀ i, Active q H i → ¬ Know l (comp q d H i)
  inj : ∀ i j, Active q H i → Active q H j →
    DyadicEq (comp q d H i) (comp q d H j) → i % q = j % q
  left : ∀ i, Active q H i ↔ Active q X (i - a.s)
  right : ∀ i, Active q H i ↔ Active q Y (i - b.s)
  many : 2 ≤ width q H

private theorem shifted_active {u : Int}
    (same : QfSupport.Same (support q H) (shifted q X u)) (i : Int) :
    Active q H i ↔ Active q X (i - u) := by
  rw [← mem_res, same, mem_shift, and_iff_right (Int.emod_emod i q)]
  exact act_congr (sub_congr (Int.emod_emod _ _) _)

/-- A lower bound for every covering run forces the third charge to be
    maximal. Omitting any active residue must then leave it unknown. -/
theorem Invoice.saturated (F : Invoice l q d G) (n : q ≠ 0)
    (h : mixed q G = 2) (e : Edge X Y H a b) (hx : X ∈ G) (hy : Y ∈ G)
    (expensive : ∀ m, RationalRun m → Covers m q d (H :: G) →
      G.length + 2 ≤ m.length) :
    InvoiceFull l q d G X Y H a b := by
  obtain ⟨short, cap⟩ := F.second h
  have cx := cap _ hx
  have cy := cap _ hy
  have x := F.all _ hx
  have y := F.all _ hy
  obtain ⟨m, add, got⟩ := e.pay F.run x y n
  have low := expensive m add.run ((F.all.mono add.sub).extend got)
  have high := add.bound
  let s := G.length + 2 - l.length
  have sx : (shifted q X a.s).length ≤ s := by rw [len_shift]; omega
  have sy : (shifted q Y b.s).length ≤ s := by rw [len_shift]; omega
  have sp : s ≤ (paid q X Y H a b).length := by omega
  obtain ⟨wx, wy, wh, _, px, py, ph⟩ := QfSupport.thirdFull (e.merge q) sx sy sp
  rw [len_shift] at wx wy
  change width q H = s at wh
  have budget : l.length + width q H = G.length + 2 := by omega
  have many : 2 ≤ width q H := by omega
  have skipGrade (i : Int) (hi : Active q H i) :
      ∃ p, l ⊆ p ∧ (∀ j, j % q ≠ i % q → Know p (comp q d H j)) ∧
        ¬ Know p (comp q d H i) := by
    obtain ⟨p, step, rest⟩ := e.leave_one F.run x y n hi
    refine ⟨p, step.sub, rest, ?_⟩
    intro known
    have lower := expensive p step.run
      ((F.all.mono step.sub).extend (Shows.restore n rest known))
    have upper := step.bound
    omega
  refine ⟨budget, wx.trans wh.symm, wy.trans wh.symm, ?_, ?_, ?_, ?_, many⟩
  · intro i hi known
    obtain ⟨_, sub, _, missing⟩ := skipGrade i hi
    exact missing (known.mono sub)
  · intro i j hi _ eq
    obtain ⟨_, _, rest, missing⟩ := skipGrade i hi
    exact Classical.byContradiction fun ne => missing ((rest j (Ne.symm ne)).of_class eq)
  · exact shifted_active (fun i => (ph i).symm.trans (px i))
  · exact shifted_active (fun i => (ph i).symm.trans (py i))

end
end Breakpoint.Project
