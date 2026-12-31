import GaNames
namespace Fixed.Tri
open Low Ratios
variable {m i j t n : Nat} {x : Int} {N : Net}

private theorem different (ht : t<4*m+15) (hj : j<2*m) (r : d m j=p m t) : False := by
  have := op_range ht
  simp only [p,seed,g₁,g₂,d,h,start,B,Q] at r
  repeat' split at r
  all_goals omega

theorem deny (ht : t<4*m+15) (hj : j<2*m) (W : Part (cal m t) (T m j) n) : False := by
  obtain ⟨u,v,p⟩ := matchLists (ask_sp hj).far W.far W.val
  have q (e) (h : e∈ask m j) : ∃ a∈cal m t,a+v=e+u := by
    obtain ⟨a,b,g⟩:=List.mem_map.mp (p.subset (List.mem_map_of_mem (f:=(·+u)) h))
    exact ⟨a,W.mem b,g⟩
  obtain ⟨a,f,g⟩:=q 0 (by simp [ask])
  obtain ⟨b,r,z⟩:=q (d m j) (by simp [ask])
  have w : Inc (cal m t) a (d m j) :=
    ⟨f,by rwa [show a+d m j=b by omega],d_pos _ _⟩
  have l := d_small hj
  exact different ht hj (cal_small ht w (by unfold start;omega))

structure First (N : Net) (m : Nat) : Prop where
  names : Labeled N m
  clear : ∀ t<4*m+15,∀ i<m, (N.pad t).out ≠ P i
  all : ∀ t<4*m+15,∀ j<2*m, ¬(N.pad t).Hits (T m j)

theorem first (g : N.Run Gate m) (ok : N.Has m) : First N m := by
  obtain ⟨f,inj,q⟩ := g.bijection ok
  refine ⟨labels inj (fun i => (g.panel i.isLt (f i).isLt (q i)).1),?_,?_⟩
  · intro t ht i _ h
    let j : Slots m := ⟨t,ht⟩
    have a : C m (f j).val=P i := (q j).trans h
    have := spaced_eq (cal_sp (f j).isLt) (link_sp i) a
    have := congrArg List.length this
    simp [link,cal] at this
  intro t ht i hi h
  let j : Slots m := ⟨t,ht⟩
  obtain ⟨n,⟨u⟩⟩ := (g.panel ht (f j).isLt (q j)).2 _ h
  exact deny (f j).isLt hi u

#print axioms first
end Fixed.Tri
