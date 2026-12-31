import GpTightRun

namespace Fixed.Tri.Tight
open Build Provide

variable {m w i j : Nat} {v : Int} {sel : Nat → Bool}

def Good (w : Nat) (v : Int) := Odd v ∧ Fits w v

theorem f_good {n : Nat} (h : 0<n) (u : n<w) : Good w (F n) :=
  ⟨(first h).out,(f_fit h).widen u⟩

theorem neg_good {n : Nat} (h : 0<n) (u : n≤w) : Good w (negTail n) :=
  ⟨(minus h).real.out,(neg_fit h).widen u⟩

theorem target_good (hj : j<2*m) (hw : linear m+8≤w) :
    Good w (T m (turn m j)) := by
  have q := start_le m
  exact ⟨(T_odd _ _).1,(T_fit (turn_bound hj)).widen (by omega)⟩

theorem branch_good (hj : j<2*m) (hw : linear m+8≤w) (hy : optimal m m<w)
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
    exact target_good hj hw
  next k =>
    have n := old j hj (by simpa using k)
    rcases h with rfl|rfl|rfl
    · exact neg_good (Nat.mul_pos (by decide : 0<2) (u_pos _ _)) n
    · exact ⟨z.1,z.2.widen y1⟩
    exact target_good hj hw

theorem shared_good (hw : linear m+8≤w) : Good w shared := by
  have b := B₀_lt m
  have a := start_le m
  have z : shared≤P 0 := by
    rw [link_word]
    exact (part make_shared.real.out (first (d:=c) (by decide)).out (e 0)).1
  have q := make_shared.real.out
  have p := P_fit (m:=m+1) (i:=0) (by omega)
  have g : B₀ (m+1)+6≤w := by
    unfold B₀ Q
    unfold linear at hw
    omega
  exact ⟨q,(p.shrink (Int.le_of_lt q.pos) z).widen g⟩

theorem bound (hw : linear m+8≤w) (hy : optimal m m<w) (old : Storage m sel w) :
    (network sel m).Bound m w := by
  intro v h
  have q := start_le m
  have b := B₀_lt m
  change Good w v
  rcases h with rfl|rfl|⟨a,ha,rfl⟩|⟨t,ht,vh⟩|⟨i,hi,vh⟩|⟨j,hj,vh⟩
  · have p : Fits 1 1 := by unfold Fits;decide
    exact ⟨Odd.one,p.widen (by omega)⟩
  · exact shared_good hw
  · have u := seed_le (dart_bound ha)
    exact f_good (seed_pos m (dart m a)) (by omega)
  · have u : (panel m (target m t)).Hits v := vh
    obtain ⟨o,hv⟩ := panel_range u
    exact ⟨o,((C_fit (Provide.target_bound ht)).shrink (Int.le_of_lt o.pos) hv).widen hw⟩
  · have x := mono m (Nat.le_of_lt hi)
    have y := mono m (i:=i+1) hi
    rcases vh with t|t|t|t <;> rw [t]
    · exact neg_good (Nat.sub_pos_of_lt (big m i).1) (by omega)
    · exact f_good (opt_pos m (i+1)) (by omega)
    · exact f_good (show 0<c by decide) (by omega)
    exact ⟨(P_odd i).1,(P_fit hi).widen (by omega)⟩
  exact branch_good hj hw hy old vh

#print axioms bound
end Fixed.Tri.Tight
