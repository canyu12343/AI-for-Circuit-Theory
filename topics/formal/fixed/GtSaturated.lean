import GtCeiling

namespace Fixed.Tri.Sweep
open Build Ratios Low
variable {m l r w : Nat} {x a b : Int} {A : Panel} {N : Net}

/-- The farthest primary leaf is present in some two-leaf piece.
    This argument is independent of which complete calibration tree
    was chosen for the largest target. -/
theorem cost_two (P : Part (cal m (lastPanel m)) x 2)
    (s : Syntax l r 1 1 x) (leaf : peak m∈P.bits) : span m≤l := by
  obtain ⟨a,_,e⟩ := P.tile
  have u := P.mem (e.symm.subset (a:=a.pos) (by simp))
  have v := P.mem (e.symm.subset (a:=a.pos+a.gap) (by simp))
  have b := e.subset leaf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  have t := a.size
  have d : z m (lastPanel m) 4<peak m := Nat.lt_trans (sizes m).2.2.1 (sizes m).2.2.2.1
  have big : span m≤a.gap := by
    have c := before u
    have f := before v
    unfold span
    omega
  have p : binary [a.pos,a.pos+a.gap]=2^a.pos*F a.gap := by
    rw [Provide.pair_eval',binary_cons,binary_cons,binary_nil,Int.add_zero]
  have h := a.val
  rw [p] at h
  have q : Dyadic x (F a.gap) := h.thenEq (Dyadic.byRight ⟨true,a.pos⟩).rev
  exact Nat.le_trans big (cost_le (F_width q)
    (Nat.le_trans (lower_range _).2 big) s)

theorem cost_four (P : Part (cal m (lastPanel m)) x 4)
    (s : Syntax l r 1 1 a) (t : Syntax l r 1 1 b)
    (g : Syntax l r a b x) (leaf : peak m∈P.bits) : span m≤l := by
  obtain ⟨u,v,e⟩ := P.cut (a:=2) (b:=2) (syntax_gate g)
    (un (syntax_gate s)) (un (syntax_gate t))
  rcases List.mem_append.mp (e.symm.subset leaf) with h|h
  · exact cost_two u s h
  exact cost_two v t h

theorem cost_eight (p : A.Run (Syntax l r) x) (s : Syntax l r 1 1 x)
    (eq : C m (lastPanel m)=A.out) : span m≤l := by
  let P : Part (cal m (lastPanel m)) A.out 8 :=
    .whole (cal_sp (last_bound m)).far eq rfl
  have leaf : peak m∈P.bits := by change peak m∈cal m (lastPanel m);simp [cal,peak]
  obtain ⟨u,v,e⟩ := P.cut (a:=4) (b:=4) (syntax_gate p.o)
    (Few.join (syntax_gate p.l) (un (syntax_gate s)) (un (syntax_gate p.one)))
    (Few.join (syntax_gate p.r) (un (syntax_gate p.two)) (un (syntax_gate p.three)))
  rcases List.mem_append.mp (e.symm.subset leaf) with h|h
  · exact cost_four u s p.one p.l h
  exact cost_four v p.two p.three p.r h

theorem calibrated (h : Feasible m w l r) : peak m<w ∧ span m≤l := by
  obtain ⟨N,g,a,b⟩ := h
  refine ⟨primary_size (b _ (a.1 _ (last_bound m))),?_⟩
  obtain ⟨f,inj,q⟩ := (run_mono syntax_gate g).bijection a
  obtain ⟨t,eq⟩ := fill inj ⟨lastPanel m,last_bound m⟩
  have e := q t
  rw [eq] at e
  exact cost_eight (g.install _ t.isLt) (g.source _ (op_range t.isLt)) e

#print axioms calibrated
end Fixed.Tri.Sweep
