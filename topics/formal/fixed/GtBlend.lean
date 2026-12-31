import GtCeiling

namespace Fixed.Tri.Sweep
open Build Provide Tight
variable {m l r w t j : Nat} {v : Int} {sel : Nat → Bool}

theorem panel_exact (ht : t<4*m+15) (hw : span m≤l) :
    (panel m t).Run (ShiftBox l r) (F (p m t)) := by
  have a := panel_run m t
  have g4 := greatest ht
  have g0 : z m t 0<z m t 1 := z_step m t 0
  have g1 : z m t 1<z m t 2 := z_step m t 1
  have g2 : z m t 2<z m t 3 := z_step m t 2
  have g3 : z m t 3<z m t 4 := z_step m t 3
  have out : ShiftBox l r (lo m t) (hi m t) (C m t) := by
    rw [closed]
    exact includeAt (join a.l.out a.r.out (z2 m t)) (by omega)
  refine ⟨?_,?_,?_,includeAt (join a.l.fst a.one.out (z_start m t)) (by omega),
    includeAt (join a.two.out a.three.out (Nat.sub_pos_of_lt (z24 m t))) (by omega),out⟩
  · exact includeAt (root (Nat.sub_pos_of_lt g0)) (show z m t 1-z m t 0≤l by omega)
  · exact includeAt (root (Nat.sub_pos_of_lt g2)) (show z m t 3-z m t 2≤l by omega)
  exact includeAt (root (Nat.sub_pos_of_lt (z_step m t 4))) (Nat.le_trans g4.2.2 hw)

theorem run_exact (h : span m≤l) (g : optimal m m≤l) (hr : Demand m sel r) :
    (network sel m).Run (ShiftBox l r) m where
  source := by
    intro a ha
    have b := seed_le (dart_bound ha)
    have c := first_le m m
    exact includeAt (root (seed_pos m (dart m a))) (by omega)
  beginX := rfl
  install := by
    intro t ht
    have b := panel_exact (r:=r) (Provide.target_bound ht) h
    unfold Tri.p at b
    rw [owner_eq] at b
    exact b
  shared := includeAt make_shared (by
    have := (lower_range m).1
    unfold B Q at this
    unfold Tri.r Q
    omega)
  newY := by
    intro i hi
    have b := mono m (Nat.le_of_lt hi)
    exact includeAt (minus (Nat.sub_pos_of_lt (big m i).1)) (by omega)
  newX := fun i hi => includeAt (root (opt_pos m (i+1))) (Nat.le_trans (mono m hi) g)
  pair := fun i _ => includeAt (lock_small (big m i).1) (by have := (big m m).1;omega)
  lock := by
    intro i hi
    have b : e i<B₀ m := link_span hi _ (by simp [link])
    have := B₀_lt m
    have := (big m m).2
    exact includeAt (lock i) (by omega)
  even := fun _ hi => use_even sel hi g (hr _ (by omega))
  odd := fun _ hi => use_odd sel hi g (hr _ (by omega))

theorem ask_exact (hj : j<2*m) (hw : peak m<w) :
    Good w (T m (turn m j)) := by
  have := lower_range m
  have := narrow m
  exact ⟨(T_odd _ _).1,(T_fit (turn_bound hj)).widen (by omega)⟩

theorem test_exact (hj : j<2*m) (hw : peak m<w) (hy : optimal m m<w)
    (old : Storage m sel w) (h : (choose sel m j).uses v) : Good w v := by
  let a := scene m j hj
  have y1 : a.y+1≤w := Nat.lt_of_le_of_lt (y_top hj) hy
  have p := a.left_small (plus j)
  have q := a.right_small (plus j)
  have z := a.legacy_small
  unfold choose at h
  split at h
  · rw [compact,dite_eq_left hj] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨p.1,p.2.widen y1⟩
    · exact ⟨q.1,q.2.widen y1⟩
    exact ask_exact hj hw
  next k =>
    have n := old j hj (by simpa using k)
    rcases h with rfl|rfl|rfl
    · exact neg_good (Nat.mul_pos (by decide : 0<2) (u_pos _ _)) n
    · exact ⟨z.1,z.2.widen y1⟩
    exact ask_exact hj hw

theorem shared_exact (hw : peak m<w) : Good w shared := by
  have z : shared≤P 0 := by
    rw [link_word]
    exact (part make_shared.real.out (Provide.first (d:=c) (by decide)).out (e 0)).1
  have q := make_shared.real.out
  have p := P_fit (m:=m+1) (i:=0) (by omega)
  have g : B₀ (m+1)+6≤w := by
    have := (lower_range m).1
    have := narrow m
    unfold B Q at *
    unfold B₀ Q
    omega
  exact ⟨q,(p.shrink (Int.le_of_lt q.pos) z).widen g⟩

theorem store_exact (hw : peak m<w) (hy : optimal m m<w) (old : Storage m sel w) :
    (network sel m).Bound m w := by
  intro v h
  have := (lower_range m).1
  have := narrow m
  have := B₀_lt m
  change Good w v
  rcases h with rfl|rfl|⟨a,ha,rfl⟩|⟨t,ht,vh⟩|⟨i,hi,vh⟩|⟨j,hj,vh⟩
  · have p : Fits 1 1 := by unfold Fits;decide
    exact ⟨Odd.one,p.widen (by omega)⟩
  · exact shared_exact hw
  · have u := seed_le (dart_bound ha)
    exact f_good (seed_pos m (dart m a)) (by omega)
  · have u : (panel m (target m t)).Hits v := vh
    obtain ⟨o,hv⟩ := panel_range u
    exact ⟨o,((cap_fits (Provide.target_bound ht)).shrink (Int.le_of_lt o.pos) hv).widen hw⟩
  · have x := mono m (Nat.le_of_lt hi)
    have y := mono m (i:=i+1) hi
    rcases vh with t|t|t|t <;> rw [t]
    · exact neg_good (Nat.sub_pos_of_lt (big m i).1) (by omega)
    · exact f_good (opt_pos m (i+1)) (by omega)
    · exact f_good (show 0<c by decide) (by omega)
    exact ⟨(P_odd i).1,(P_fit hi).widen (by omega)⟩
  exact test_exact hj hw hy old vh

theorem blend (a : peak m<w) (b : span m≤l) (p : optimal m m<w) (q : optimal m m≤l)
    (h : Storage m sel w) (e : Demand m sel r) :
    Witness m w l r (network sel m) :=
  ⟨rfl,Tight.run _ _,Tight.has _ _,store_exact a p h,run_exact b q e⟩

#print axioms blend
end Fixed.Tri.Sweep
