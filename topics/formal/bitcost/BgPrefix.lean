import BgCore
namespace LP
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem le_ord {k n:Nat} (h:n≤k) (x:Nat) : n≤ord k x ↔ x%2^n=0:=by
  induction n generalizing k x with
  | zero=>simp [Nat.mod_one]
  | succ n ih=>
    cases k with
    | zero=>omega
    | succ k=>
      rw [ord,Nat.pow_succ']
      by_cases b:x%2=1
      · rw [ite_eq_left b]
        constructor
        · omega
        intro e
        have:=Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero e))
        omega
      obtain ⟨y,rfl⟩:=Nat.dvd_of_mod_eq_zero (show x%2=0 by omega)
      rw [ite_eq_right b,Nat.mul_div_cancel_left _ (by decide),Nat.mul_mod_mul_left]
      have:=ih (show n≤k by omega) y
      omega

theorem dist_adj {u v:Nat} (l:v≤u) (k:Nat) :
    dist u v%k=0 ↔ u%k=v%k:=by
  have e:dist u v+v=u:=by unfold dist;omega
  constructor
  · intro h
    conv=>lhs;rw [←e,Nat.add_mod,h,Nat.zero_add,Nat.mod_mod]
  intro h
  have a:=Nat.div_add_mod u k
  have b:=Nat.div_add_mod v k
  obtain ⟨t,r⟩:=Nat.dvd_sub (Nat.dvd_mul_right k (u/k)) (Nat.dvd_mul_right k (v/k))
  exact Nat.mod_eq_zero_of_dvd ⟨t,by omega⟩

theorem dist_flip (x y:Nat) : dist x y=dist y x:=by unfold dist;omega

theorem le_order {i:Nat} (l:i≤11) (x y:Nat) :
    i≤order x y ↔ x%2^i=y%2^i:=by
  rw [order,le_ord l]
  rcases Nat.le_total y x with b|b
  · exact dist_adj b _
  rw [dist_flip,dist_adj b,eq_comm]

theorem order_max (x y:Nat) : order x y≤11:=ord_le _ _

theorem order_flip (x y:Nat) : order x y=order y x:=by
  rw [order,dist_flip]; rfl

theorem order_triangle (x y z:Nat) :
    min (order x y) (order y z) ≤ order x z:=by
  let t:=min (order x y) (order y z)
  have l:t≤11:=Nat.le_trans (Nat.min_le_left _ _) (order_max x y)
  apply (le_order l _ _).mpr
  exact ((le_order l _ _).mp (Nat.min_le_left _ _)).trans
    ((le_order l _ _).mp (Nat.min_le_right _ _))

theorem order_small {u v:Nat} (l:v<u) : order u v≤u.log2:=by
  apply (Nat.le_log2 (by omega)).mpr
  apply Classical.byContradiction
  intro e
  have h:=(le_order (order_max u v) u v).mp (Nat.le_refl _)
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (show v<2^(order u v) by omega)] at h
  omega

/-- Largest number of trailing bits already available, truncated at eleven. -/
def overlap (u:Nat) : List Nat→Nat
  | []=>order u 1
  | a::t=>max (order u a) (overlap u t)

theorem overlap_max (u:Nat) (t:List Nat) : overlap u t≤11:=by
  induction t with
  | nil=>exact order_max u 1
  | cons a t ih=>rw [overlap];have:=order_max u a;omega

theorem overlap_mem {v:Nat} {t:List Nat} (m:v∈1::t) (u:Nat) : order u v≤overlap u t:=by
  induction t with
  | nil=>simp only [List.mem_singleton] at m;subst v;exact Nat.le_refl _
  | cons a t ih=>
    rw [overlap]
    rcases List.mem_cons.mp m with e|w
    · exact Nat.le_trans (ih (List.mem_cons.mpr (.inl e))) (Nat.le_max_right _ _)
    rcases List.mem_cons.mp w with rfl|z
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih (List.mem_cons.mpr (.inr z))) (Nat.le_max_right _ _)

theorem overlap_triangle (u v:Nat) (t:List Nat) :
    min (order u v) (overlap v t) ≤ overlap u t:=by
  induction t with
  | nil=>exact order_triangle _ _ _
  | cons a t ih=>
    rw [overlap,overlap]
    have:=order_triangle u v a
    omega

theorem overlap_perm {X Y:List Nat} (pa:X.Perm Y) (z:Nat) : overlap z X=overlap z Y:=by
  induction pa with
  | nil=>rfl
  | cons a _ ih=>rw [overlap,overlap,ih]
  | swap a b t=>simp only [overlap];omega
  | trans _ _ a b=>exact a.trans b

def fresh (u:Nat) (t:List Nat) := 11-overlap u t

def residues : List Nat→Nat
  | []=>0
  | u::t=>fresh u t+residues t

theorem residues_perm {X Y:List Nat} (pa:X.Perm Y) : residues X=residues Y:=by
  induction pa with
  | nil=>rfl
  | cons a p ih=>rw [residues,residues,ih,fresh,fresh,overlap_perm p]
  | swap a b t=>
    have h:=overlap_triangle a b t
    have i:=overlap_triangle b a t
    rw [order_flip b] at i
    simp only [residues,fresh,overlap,order_flip b a]
    have:=overlap_max a t;have:=overlap_max b t;have:=order_max a b
    omega
  | trans _ _ a b=>exact a.trans b

theorem base_residues : residues T=161:=by decide +kernel
theorem base_widths : (T.map width).sum=169:=by decide +kernel
theorem base_len : T.length=25:=rfl


/-- Each removed input has an earlier representative matching its relevant
    low bits. The relation is independent of the auxiliary-label order. -/
inductive Prefix : Path→Prop where
  | nil : Prefix []
  | cons {L:Path} {c:Step} (tail:Prefix L)
      (px:order c.z c.x≤overlap c.z (outputs L))
      (py:order c.z c.y≤overlap c.z (outputs L)) : Prefix (c::L)

theorem low_bits {c:Step} (q:Sound c) :
    debit c≤max (order c.z 1) (max (order c.z c.x) (order c.z c.y))+1:=by
  have:=q.flag
  rw [debit]
  by_cases e:0<c.g
  · have:=(q.identity e).1;omega
  omega

theorem Prefix.estimate {L:Path} (p:Prefix L) (s:∀c∈L,Sound c) :
    residues (outputs L)+(L.map debit).sum+(L.map slack).sum ≤ 12*L.length:=by
  induction p with
  | nil=>exact Nat.le_refl _
  | @cons L c _ x y ih=>
    have f:=ih fun t m=>s t (List.mem_cons_of_mem _ m)
    have h:=low_bits (s c (List.mem_cons.mpr (.inl rfl)))
    have h0:=overlap_mem (t:=outputs L) (List.mem_cons_self) c.z
    have m:=overlap_max c.z (outputs L)
    rw [show outputs (c::L)=c.z::outputs L from rfl,residues,fresh]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [slack]
    omega

def Enough (L:Path) (H:List Nat) :=
  181+4*H.length≤(H.map width).sum+residues (H++T)+(L.map slack).sum

def High (L:Path) (H:List Nat) :=
  50+(L.map debit).sum≤8*H.length+((outputs L).map width).sum

theorem Enough.high {L:Path} {H:List Nat} {b:Bool} (a:Enough L H) (p:Prefix L)
    (r:Ready b H L) (pa:(outputs L).Perm (required H)) : High L H:=by
  have pf:=p.estimate r.all_sound
  have perm:(outputs L).Perm (H++T):=pa.trans List.perm_append_comm
  have len:=perm.length_eq
  rw [outputs,List.length_map,List.length_append,base_len] at len
  rw [residues_perm perm] at pf
  rw [High,sum_perm perm,List.map_append,List.sum_append,base_widths]
  rw [Enough] at a
  omega

end LP
