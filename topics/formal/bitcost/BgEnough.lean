import BgWeight
import BgQuota
namespace LP
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

variable {L:Path} {H S:List Nat} {x y:Nat} {b:Bool}

def Eligible (H:List Nat) := ∀h∈H,Optional h

theorem Eligible.take (m:Eligible H) (p:S.Perm H) : Eligible S:=
  fun x h=>m x (p.subset h)

theorem Eligible.tail (m:Eligible (x::H)) : Eligible H:=
  fun y t=>m y (List.mem_cons_of_mem _ t)

theorem Ready.perm (h:Ready b H L) (p:S.Perm H) : Ready b S L:=by
  have aux {x:Nat} {t:List Nat} (m:Here b H t x) : Here b S t x:=
    m.elim Or.inl fun a=>Or.inr ⟨a.1,fun z=>a.2 (p.subset z)⟩
  induction h with
  | nil=>exact .nil
  | @cons c _ _ s px py k ih=>
    refine .cons ih s (aux px) (aux py) ?_
    have eq:S.contains 1027=H.contains 1027:=by
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem,List.contains_iff_mem,p.mem_iff]
    rw [skip,eq];exact k

theorem refund_bound (H:List Nat) : count 4 (unlocked H)≤(H.map refund).sum:=by
  induction H with
  | nil=>exact Nat.le_refl _
  | cons z H ih=>
    rw [show unlocked (z::H)=unlock z ||| unlocked H from rfl,List.map_cons,List.sum_cons,refund]
    have:=count_union 4 (unlock z) (unlocked H)
    omega

theorem pay_four (H:List Nat) : 4≤residual H+(H.map refund).sum:=by
  have e:count 10 (unlocked H)≤count 4 (unlocked H)+6:=by
    have h:∀k x:Nat,count (4+k) x≤count 4 x+k:=by
      intro k x
      induction k with
      | zero=>simp
      | succ k ih=>rw [←Nat.add_assoc,count_succ];split <;> omega
    exact h 6 _
  have:=refund_bound H
  unfold residual
  omega

theorem helper_table (o:Optional x) :
    initial x=overlap x T ∧ 4+refund x+marked x≤score x:=by
  have h:=helper_rows o.1
  rw [checkWeight,decide_eq_true_eq] at h
  exact ⟨h.1,h.2 o⟩

theorem addend_eq (o:Optional x) (S:List Nat) : addend x S=overlap x (S++T):=by
  induction S with
  | nil=>exact (helper_table o).1
  | cons y S ih=>
    rw [List.cons_append,overlap,←ih]
    rfl

theorem charge_eq (v:Eligible H) :
    161+charge H=(H.map width).sum+residues (H++T):=by
  induction H with
  | nil=>simp [charge,base_residues]
  | cons h H ih=>
    have t:=ih v.tail
    rw [charge,addend_eq (v h List.mem_cons_self),List.map_cons,List.sum_cons,
      List.cons_append,residues,fresh]
    omega

theorem overlap_tail (d:∀u∈H,u<x) :
    overlap x (H++T)≤max (overlap x T) x.log2:=by
  induction H with
  | nil=>exact Nat.le_max_left _ _
  | cons u H ih=>
    have t:=ih (fun z m=>d z (List.mem_cons_of_mem _ m))
    rw [List.cons_append,overlap]
    have:=order_small (d u List.mem_cons_self)
    omega

theorem lower_ordered (v:Eligible H) (nd:H.Nodup) (h:H.Pairwise (fun a b=>b≤a)) :
    4*H.length+(H.map marked).sum+(H.map refund).sum≤charge H:=by
  induction H with
  | nil=>decide
  | cons x H ih=>
    rw [List.nodup_cons] at nd
    rw [List.pairwise_cons] at h
    have t:=ih v.tail nd.2 h.2
    have small:∀y∈H,y<x:=by
      intro y m
      have e:x≠y:=fun eq=>nd.1 (eq.symm ▸ m)
      have:=h.1 y m
      omega
    have o:=v x List.mem_cons_self
    obtain ⟨u,q⟩:=helper_table o
    rw [score,u] at q
    have p:=overlap_tail small
    rw [charge,addend_eq o]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem lower_general (v:Eligible H) (nd:H.Nodup) :
    4*H.length+(H.map marked).sum+(H.map refund).sum≤charge H:=by
  let le:=fun a b:Nat=>decide (b≤a)
  let S:=H.mergeSort le
  have p:S.Perm H:=List.mergeSort_perm H le
  have sorted:S.Pairwise (fun a b=>b≤a):=by
    have trans:∀a b c,le a b=true→le b c=true→le a c=true:=by
      simp only [le,decide_eq_true_eq];intros;omega
    have total:∀a b,(le a b || le b a)=true:=by
      simp only [le,Bool.or_eq_true_iff,decide_eq_true_eq];intros;omega
    exact (List.pairwise_mergeSort trans total H).imp fun t=>of_decide_eq_true t
  have vs:=v.take p
  have q:=lower_ordered vs (p.nodup_iff.mpr nd) sorted
  have eq:=charge_eq vs
  rw [sum_perm p,residues_perm (p.append_right T),←charge_eq v] at eq
  rw [p.length_eq,sum_perm p,sum_perm p] at q
  omega

def Large (H:List Nat) := 20+4*H.length≤charge H+residual H

theorem Large.high (big:Large H) (v:Eligible H) (r:Ready false H L) (p:Prefix L)
    (pa:(outputs L).Perm (required H)) : High L H:=by
  apply Enough.high _ p r pa
  have e:=residual_sum r pa
  have u:=charge_eq v
  rw [Large] at big
  rw [Enough]
  omega

theorem by_marks (v:Eligible H) (nd:H.Nodup) (big:16≤(H.map marked).sum) :
    Large H:=by
  have q:=lower_general v nd
  have:=pay_four H
  rw [Large]
  omega

theorem four_each (H:List Nat) : 4*H.length≤(H.map marked).sum:=by
  induction H with
  | nil=>decide
  | cons t H ih=>
    rw [List.length_cons,List.map_cons,List.sum_cons,marked]
    split <;> omega

end LP
