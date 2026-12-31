import BgMRows
namespace LP
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200

variable {u z x y a b:Nat} {c:Step} {H X:List Nat} {L:Path}

theorem unlock_mem (m:u∈H) {j:Nat} (h:(unlock u).testBit j=true) :
    (unlocked H).testBit j=true:=by
  induction H with
  | nil=>simp at m
  | cons w H ih=>
    change (unlock w ||| unlocked H).testBit j=true
    rw [Nat.testBit_or,Bool.or_eq_true_iff]
    rcases List.mem_cons.mp m with rfl|s
    · exact Or.inl h
    exact Or.inr (ih s)

theorem unlock_input (m:u∈pool false H) {j:Nat} (h:(unlock u).testBit j=true) :
    (unlocked H).testBit j=true:=by
  have t:u∈pool false [] ∨ u∈H:=by
    simp only [pool,required,List.mem_append,List.append_nil] at m ⊢
    rcases m with s|s|s
    · exact .inl (.inl s)
    · exact .inl (.inr s)
    exact .inr s
  rcases t with free|hit
  · have e:=beq_iff_eq.mp (List.all_eq_true.mp unlock_free u free)
    rw [e,Nat.zero_testBit] at h
    contradiction
  exact unlock_mem hit h

theorem quota_le (z:Nat) (h:∀i,a.testBit i=true→b.testBit i=true) :
    quota z b≤quota z a:=by
  have l:count 10 (wanted z &&& a)≤count 10 (wanted z &&& b):=by
    apply count_mono
    intro i t
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at t ⊢
    exact ⟨t.1,h i t.2⟩
  unfold quota;omega

theorem quota_inputs (px:x∈pool false H) (py:y∈pool false H) (z:Nat) :
    quota z (unlocked H)≤quota z (unlock x ||| unlock y):=by
  apply quota_le
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true_iff] at h
  exact h.elim (unlock_input px) (unlock_input py)

theorem quota_local (s:Sound c) (px:c.x∈pool false H) (py:c.y∈pool false H)
    (hit:c.z∈T) : quota c.z (unlocked H) ≤ slack c:=by
  have z:=List.all_eq_true.mp target_zero _ hit
  rw [Bool.or_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at z
  rcases z with m|m
  · by_cases e:0<c.g
    · have test:=List.all_eq_true.mp (margin_rows c.z m) _ s.tagY.mem_odd
      have oo:=s.identity e
      rw [checkMargin,ite_eq_right (Ne.symm s.ny)] at test
      dsimp only at test
      rw [oo.1,oo.2,ite_eq_right s.nx,decide_eq_true_eq] at test
      rw [slack,debit,oo.1,(s.shape e).2]
      have:=quota_inputs px py c.z
      omega
    have r:=List.all_eq_true.mp target_credit _ hit
    rw [checkRoot,decide_eq_true_eq] at r
    have le:quota c.z (unlocked H)≤quota c.z 0:=quota_le _ (fun _ w=>by simp at w)
    rw [slack,debit]
    have:=s.flag
    omega
  rw [quota,m,count_zero]
  omega

theorem count_inter (k u w:Nat) : count k (u &&& w) ≤ count k u:=by
  apply count_mono
  intro i h
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at h
  exact h.1

theorem bill_join (u w a:Nat) :
    count 10 (u ||| w)-count 10 ((u ||| w) &&& a) ≤
    (count 10 u-count 10 (u &&& a))+(count 10 w-count 10 (w &&& a)):=by
  rw [Nat.and_or_distrib_right]
  have e:=count_union 10 u w
  have g:=count_union 10 (u &&& a) (w &&& a)
  have q:count 10 (u &&& a &&& (w &&& a))≤count 10 (u &&& w):=by
    apply count_mono
    intro i h
    simp only [Nat.testBit_and,Bool.and_eq_true_iff] at h ⊢
    exact ⟨h.1.1,h.2.1⟩
  omega

def wants (X:List Nat) := (X.map wanted).foldr Nat.lor 0

theorem total_quota (a:Nat) (X:List Nat) :
    count 10 (wants X)-count 10 (wants X &&& a)≤(X.map (per a)).sum:=by
  induction X with
  | nil=>change count 10 0-count 10 (0 &&& a)≤0;rw [count_zero];omega
  | cons z X ih=>
    rw [show wants (z::X)=wanted z ||| wants X from rfl,List.map_cons,List.sum_cons,per,quota]
    have:=bill_join (wanted z) (wants X) a
    omega

theorem residual_le (H:List Nat) : residual H≤(T.map (per (unlocked H))).sum:=by
  have p:=total_quota (unlocked H) T
  rw [show wants T=1023 from base_mask,show count 10 1023=10 by decide +kernel] at p
  have u:=count_inter 10 (unlocked H) 1023
  rw [Nat.and_comm] at u
  unfold residual
  omega

theorem residual_sum (r:Ready false H L) (p:(outputs L).Perm (required H)) :
    residual H≤(L.map slack).sum:=by
  have sub:=r.sub p.subset
  let f:=fun z=>if z∈T then quota z (unlocked H) else 0
  have h:((outputs L).map f).sum≤(L.map slack).sum:=by
    have s:=r.all_sound
    clear r p
    induction L with
    | nil=>exact Nat.le_refl _
    | cons c L ih=>
      have t:=ih (fun a m=>sub a (List.mem_cons_of_mem _ m))
        fun a m=>s a (List.mem_cons_of_mem _ m)
      have u:f c.z≤slack c:=by
        dsimp only [f]
        split
        · next hit=>
          have px:=sub c (List.mem_cons_self)
          exact quota_local (s c (List.mem_cons_self)) px.1 px.2 hit
        exact Nat.zero_le _
      rw [show outputs (c::L)=c.z::outputs L from rfl,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add u t
  have eq:T.map f=T.map (per (unlocked H)):=by
    apply List.map_congr_left
    intro z m
    exact ite_eq_left m
  rw [sum_perm p,required,List.map_append,List.sum_append,eq] at h
  have:=residual_le H
  omega

end LP
