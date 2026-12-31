import SuDepthPlan

/-!
For an odd table word of weight at least two, split the occupied
positions into two halves by cardinality. The two subtotals have
opposite parity. Both normalized factors are strictly smaller than the
word and already present. This costs exactly one gate per new table
word, now with its minimum possible unsigned depth.
-/
namespace Shift.Positive

private theorem timed_put {p q u v x y cap d : Nat} {a : Plan} (ok : Timed cap a)
    (hu : Ready a u d) (hv : Ready a v d) (ex : x=2^p*u) (ey : y=2^q*v)
    (lt : p<q) (lim : x+y≤cap) :
    ∃ g : Gate, Timed cap ((g,d+1)::a) ∧ Ready ((g,d+1)::a) g.val (d+1) ∧
      x+y=2^p*g.val := by
  let g : Gate := ⟨u,v,q-p⟩
  have pos : 0 < g.shift := Nat.sub_pos_of_lt lt
  have eq : x+y = 2^p * g.val := by
    dsimp only [g,Gate.val]
    rw [ex,ey,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have bd : g.val ≤ cap :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2) (n := p)))
      (Nat.le_trans (Nat.le_of_eq eq.symm) lim)
  exact ⟨g,.step ok hu hv pos bd,Ready.head (odd_join _ _ _ hu.1 pos),eq⟩

theorem combine {p q u v x y cap d : Nat} {a : Plan} (ok : Timed cap a)
    (hu : Ready a u d) (hv : Ready a v d) (ex : x=2^p*u) (ey : y=2^q*v)
    (ne : p≠q) (lim : x+y≤cap) :
    ∃ g : Gate, Timed cap ((g,d+1)::a) ∧ Ready ((g,d+1)::a) g.val (d+1) ∧
      x+y=2^(min p q)*g.val := by
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    exact timed_put ok hu hv ex ey h lim
  · rw [Nat.min_eq_right (Nat.le_of_lt h),Nat.add_comm x y]
    exact timed_put ok hv hu ey ex h (by omega)

theorem odd_shift_zero {z p u : Nat} (odd : z%2=1) (eq : z = 2^p*u) : p=0 := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [Nat.pow_succ,Nat.mul_comm (2^p),Nat.mul_assoc] at eq
    omega

private theorem timed_next {x cap : Nat} {a : Plan}
    (h : Timed cap a) (odd : x%2=1) (big : 1<x) (lim : x≤cap)
    (all : ∀ u, u%2=1 → u<x → Ready a u (rank (wt u))) :
    ∃ row : Gate × Nat, Timed cap (row::a) ∧ Ready (row::a) x (rank (wt x)) := by
  obtain ⟨y,z,eq,py,pz,sy,sz⟩ := split_weight odd big
  obtain ⟨p,u,ou,ey⟩ := odd_part y py
  obtain ⟨q,v,ov,ez⟩ := odd_part z pz
  have uy : u ≤ y := by
    rw [ey]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have vz : v ≤ z := by
    rw [ez]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have ly := all u ou (by omega)
  have lz := all v ov (by omega)
  rw [ey,wt_scale] at sy
  rw [ez,wt_scale] at sz
  have ex : x=2^p*u+2^q*v := by rw [eq,ey,ez]
  have ne : p≠q := by
    intro e
    rw [e,← Nat.mul_add] at ex
    have := odd_shift_zero odd ex
    rw [this,Nat.pow_zero,Nat.one_mul] at ex
    omega
  have step := wt_step x
  have pos := wt_pos (n:=x/2) (by omega)
  have depth := rank_spec (wt x)
  cases dr : rank (wt x) with
  | zero => rw [dr,Nat.pow_zero] at depth; omega
  | succ d =>
    rw [dr,Nat.pow_succ] at depth
    obtain ⟨g,hg,ready,eg⟩ := combine (d:=d) h
      (ly.later (rank_min (by omega))) (lz.later (rank_min (by omega)))
      ey ez ne (by omega)
    rw [←eq] at eg
    rw [odd_shift_zero odd eg,Nat.pow_zero,Nat.one_mul] at eg
    exact ⟨(g,d+1),hg,eg.symm ▸ ready⟩

private theorem timed_list (cap n : Nat) (hm : 2*n+1 ≤ cap) :
    ∃ a, Timed cap a ∧ a.length=n ∧
      ∀ u, u%2=1 → u≤2*n+1 → Ready a u (rank (wt u)) := by
  induction n with
  | zero =>
    refine ⟨[],.empty,rfl,?_⟩
    intro u odd hu
    have : u=1 := by omega
    subst u
    exact Ready.unit _ _
  | succ n ih =>
    obtain ⟨a,h,len,all⟩ := ih (by omega)
    obtain ⟨row,h',r⟩ := timed_next h (x:=2*(n+1)+1) (by omega) (by omega) hm
      (fun u odd hu => all u odd (by omega))
    refine ⟨row::a,h',by simp [len],?_⟩
    intro u odd hu
    by_cases eq : u=2*(n+1)+1
    · rw [eq]; exact r
    · exact (all u odd (by omega)).mono (by intro z hz; exact List.mem_cons_of_mem _ hz)

def ReadyTable (cap b : Nat) (a : Plan) : Prop :=
  ∀ u, u%2=1 → u<2^b → u≤cap → Ready a u (rank (wt u))

theorem ReadyTable.mono {cap b : Nat} {a c : Plan} (tab : ReadyTable cap b a) (ac : a ⊆ c) :
    ReadyTable cap b c := fun u ho hu hm => (tab u ho hu hm).mono ac

theorem timed_initial {cap b : Nat} (odd : cap%2=1) (hb : 0<b) :
    ∃ a, Timed cap a ∧ 2*(a.length+1)≤2^b ∧ ReadyTable cap b a := by
  have even : 2^b % 2 = 0 := by
    cases b with
    | zero => omega
    | succ b => rw [Nat.pow_succ]; omega
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  let n := min (cap / 2) (2^b / 2 - 1)
  obtain ⟨a,h,len,all⟩ := timed_list cap n (by unfold n; omega)
  exact ⟨a,h,by rw [len]; unfold n; omega, fun u ho hu hm => all u ho (by unfold n; omega)⟩

end Shift.Positive
