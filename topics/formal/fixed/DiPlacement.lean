import DiAnchor

namespace Fixed.Quad
open Ratios Build Low
open Single (ss)

variable {p r a b u v i j k : Nat} {x y : Int}

private theorem digits_score (s t : Bool) (p u v : Nat) :
    ss [(s,p),(s,p+u),(t,0),(t,v)] =
      (if s then 2^p*(1+2^u) else -(2^p*(1+2^u))) +
      (if t then 1+2^v else -(1+2^v)) := by
  cases s <;> cases t <;>
    simp [ss,Single.dot,Int.pow_add,Int.mul_add] <;> omega

private theorem actual_pair (h : EqAt p r (1+2^u) (1+2^v) (Anchor i j k)) :
    ∃ s t : Bool, ss [(s,p),(s,p+u),(t,0),(t,v)]=2^r*binary [0,i,k,k+j] := by
  rw [anchor_support] at h
  rcases h with h|h|h
  · exact ⟨true,true,by rw [digits_score];exact h⟩
  · exact ⟨true,false,by rw [digits_score,Int.sub_eq_add_neg] at *;exact h⟩
  refine ⟨false,true,?_⟩
  rw [digits_score]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  omega

/-- The physical gate has no right shift. Its translated pair and
    unshifted pair partition the four positions, in port order. -/
theorem anchor_ports (hi : 2<i) (hj : 2<j) (hk : i+3≤k)
    (h : EqAt p r (1+2^u) (1+2^v) (Anchor i j k)) :
    r=0 ∧ 0<p ∧ [p,p+u,0,v].Perm [0,i,k,k+j] := by
  have sep := anchor_apart hi hj hk
  obtain ⟨s,t,e⟩ := actual_pair h
  rw [←binary_shift] at e
  have m := Single.rigid_two (sep.far.translate r) e (by simp)
  have n : [p,p+u,0,v].Perm ([0,i,k,k+j].map (·+r)) := by
    simpa [List.map_map,Function.comp_def] using m.map Prod.snd
  have zr : r=0 := by
    obtain ⟨_,_,q⟩ := List.mem_map.mp (n.subset (a:=0) (by simp))
    omega
  have pos : [p,p+u,0,v].Perm [0,i,k,k+j] := by simpa [zr] using n
  have far := sep.far.perm pos.symm
  have lim : p+2≤0 ∨ 0+2≤p := (List.pairwise_cons.mp far).1 _ (by simp)
  exact ⟨zr,by omega,pos⟩

theorem at_anchor (hi : 2<i) (hj : 2<j) (hk : i+3≤k)
    (l : EqAt u a 1 1 x) (g : EqAt v b 1 1 y)
    (op : EqAt p r x y (Anchor i j k) ∨ EqAt p r y x (Anchor i j k)) :
    AnchorResult i j k u v ∧ a=0 ∧ b=0 ∧ x=1+2^u ∧ y=1+2^v ∧
    r=0 ∧ 0<p ∧ ([p,p+u,0,v].Perm [0,i,k,k+j] ∨ [p,p+v,0,u].Perm [0,i,k,k+j]) := by
  have basic := anchor_gate hi hj hk (source_eq l) (source_eq g) (gate_eq op)
  obtain ⟨ea,eb,ex,ey⟩ := anchor_values hi hj hk l g (gate_eq op)
  refine ⟨basic,ea,eb,ex,ey,?_⟩
  rw [ex,ey] at op
  rcases op with f|f
  · obtain ⟨w,q,h⟩ := anchor_ports hi hj hk f
    exact ⟨w,q,.inl h⟩
  obtain ⟨w,q,h⟩ := anchor_ports hi hj hk f
  exact ⟨w,q,.inr h⟩

theorem anchor_not_direct (hi : 2<i) (hj : 2<j) (hk : i+3≤k) :
    ¬ EqAt u a 1 1 (Anchor i j k) := by
  intro h
  rw [anchor_support] at h
  exact anchor_excludes_source (anchor_apart hi hj hk) rfl (source_eq h)

end Fixed.Quad
