import BgBridge

namespace LP
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

variable {q:Bool} {u v x z:Nat} {l t:Net} {c a:Cell} {H:List Nat}

theorem disjoint_T : ∀u∈T,u∉E8 ∧ u∉E9 ∧ u≠1:=by decide +kernel
theorem disjoint {q:Bool} (m:u∈T) : u∉subgroup q:=by
  cases q
  · exact (disjoint_T u m).1
  exact (disjoint_T u m).2.1

theorem seen (cl:Legal l) (m:a∈l) : a.y∈1::labels l:=by
  induction cl with
  | base=>simp at m
  | @step c l _ _ hy _ ih=>
    have incl:1::labels l⊆1::labels (c::l):=by
      intro v e;rcases List.mem_cons.mp e with rfl|e
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    rcases List.mem_cons.mp m with rfl|t
    · exact incl hy
    exact incl (ih t)

theorem kept_outside (m:(u:Int)∈labels l) (lim:u∉subgroup q) :
    u∈outputs (keep q l):=by
  rcases split_keep (q:=q) m with k|⟨c,_,t,e⟩
  · simpa using k
  have p:=(dropped_iff.mp t).1
  rw [e,Int.toNat_natCast] at p
  exact (lim p).elim

theorem inputs_present (cl:Legal l) (m:(u:Int)∈1::labels l) :
    u∈1::outputs (keep q l) ∨ u∈subgroup q ∧ (u=1027→3∈outputs (keep q l)):=by
  rcases List.mem_cons.mp m with e|m
  · left;have hu:u=1:=by omega
    subst u;exact List.mem_cons_self
  rcases split_keep (q:=q) m with k|⟨c,h,t,e⟩
  · exact .inl (List.mem_cons_of_mem _ (by simpa using k))
  have p:=dropped_iff.mp t
  rw [e,Int.toNat_natCast] at p
  right;refine ⟨p.1,?_⟩
  intro eq
  have y:=p.2 eq
  have a:=seen cl h
  have yy:c.y=(3:Nat):=by omega
  rw [yy] at a
  exact kept_outside ((List.mem_cons.mp a).resolve_left (by decide)) (by cases q <;> decide)

theorem unique_source (nd:(labels l).Nodup) (a0:a∈l) (c0:c∈l) (e:a.z=c.z) :
    a=c:=by
  induction l with
  | nil=>simp at a0
  | cons d t ih=>
    rw [labels,List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp a0 with rfl|h <;> rcases List.mem_cons.mp c0 with rfl|k
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,k,e.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,h,e⟩)).elim
    exact ih nd.2 h k

def Separate (q:Bool) (H:List Nat) (l:Net) :=
  ∀a∈l,dropped q a=true→a.z.toNat∉H

theorem separated (cl:Legal l) (fit:Fits l 11) (nd:Distinct l)
    (pa:(outputs (keep q l)).Perm (required H)) : Separate q H l:=by
  intro a ma t f
  have m:a.z.toNat∈outputs (keep q l):=pa.symm.subset (List.mem_append.mpr (.inr f))
  obtain ⟨c,mc,r,e⟩:=out_keep.mp m
  have s:=all_clean cl fit nd
  have p:=(s a ma).out.1;have u:=(s c mc).out.1
  have eq:=unique_source (List.nodup_cons.mp nd).2 ma mc (by omega)
  rw [eq,r] at t;contradiction

theorem here_transfer {w:Int} (ne:1∉H) (m:w∈1::labels l)
    (r:Separate q H l) : Here q H (outputs (keep q l)) w.toNat:=by
  rcases List.mem_cons.mp m with e|m
  · subst w;right;exact ⟨List.mem_cons_self,ne⟩
  rcases split_keep (q:=q) m with k|⟨a,h,t,e⟩
  · exact .inl k
  right;rw [←e]
  exact ⟨List.mem_cons_of_mem _ (dropped_iff.mp t).1,r _ h t⟩

theorem skip_transfer (cl:Legal t) (hx:c.x∈1::labels t) (hy:c.y∈1::labels t)
    (sub:outputs (keep q t)⊆required H) (nz:c.z∉1::labels t)
    (fit:Fits t 11) : skip H c.x.toNat c.y.toNat c.z.toNat=false:=by
  have aux {w:Int} (m:w∈1::labels t) (w1:w.toNat=1027)
      (z3:c.z.toNat=3) : 1027∈H:=by
    have h:((1027:Nat):Int)∈1::labels t:=by
      have u:w=(1027:Nat):=by omega
      exact u ▸ m
    rcases inputs_present (q:=q) cl h with present|⟨_,pr⟩
    · have v:=sub ((List.mem_cons.mp present).resolve_left (by decide))
      exact (List.mem_append.mp v).resolve_left (by decide +kernel)
    have e:=(keep_label cl fit (pr rfl)).1
    have z:c.z=(3:Nat):=by omega
    exact (nz (List.mem_cons_of_mem _ (z.symm ▸ e))).elim
  simp only [skip,Bool.and_eq_false_iff,Bool.not_eq_false',List.contains_iff_mem,
    Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  grind


theorem carry_ready (cl:Legal l) (fit:Fits l 11) (nd:Distinct l) (ne:1∉H)
    (sub:outputs (keep q l)⊆required H) (r:Separate q H l) : Ready q H (keep q l):=by
  induction cl with
  | base=>exact .nil
  | @step c t old hx hy ok ih=>
    have sr:Separate q H t:=fun a m=>r _ (List.mem_cons_of_mem _ m)
    have ts:outputs (keep q t)⊆required H:=by
      intro z m
      apply sub
      rw [keep];split
      · exact m
      exact List.mem_cons_of_mem _ m
    obtain ⟨nz,ndt⟩:=distinct_head nd
    have tail:=ih fit.tail ndt ts sr
    have s:=all_clean (.step old hx hy ok) fit nd c List.mem_cons_self
    rw [keep];split
    · exact tail
    exact Ready.cons tail s.rep (here_transfer ne hx sr) (here_transfer ne hy sr)
      (skip_transfer old hx hy ts nz fit.tail)

def power (q:Bool) := if q then 9 else 8

theorem group_low {v:Nat} (h:v∈subgroup q) (ne:v≠1027) :
    v%2^(power q)=1:=by
  have k:∀w∈subgroup q,w≠1027→w%2^(power q)=1:=by cases q <;> decide +kernel
  exact k _ h ne

theorem group_in {z:Nat} (h:Tag z) (a:z≠1) (b:z%2^(power q)=1) :
    z∈subgroup q:=by
  have k:∀w∈oddList,w≠1→w%2^(power q)=1→w∈subgroup q:=by cases q <;> decide +kernel
  exact k _ h.mem_odd a b

theorem replacing_one (s:Clean c) (m:dropped q c=false)
    (b:u∈subgroup q) (a:u≠1027) : order c.z.toNat u≤order c.z.toNat 1:=by
  have z:=s.out.1
  have outside:c.z.toNat%2^(power q)≠1:=by
    intro cc
    have zz:=s.notroot
    have nz:c.z.toNat≠1027:=by
      intro e;rw [e] at cc
      cases q <;> contradiction
    have d:=(dropped_iff (c:=c) (q:=q)).mpr
      ⟨group_in (valid_tag s.out) (by omega) cc,fun h=>(nz h).elim⟩
    rw [m] at d;contradiction
  have r:=group_low b a
  have lim:power q≤11:=by cases q <;> decide
  have low:power q≤order u 1:=(le_order lim u 1).mpr (by rw [r];cases q <;> decide)
  have bound:order c.z.toNat u<power q:=by
    apply Nat.lt_of_not_ge
    intro e
    exact outside (((le_order lim _ _).mp e).trans r)
  have:=order_triangle c.z.toNat u 1
  omega

theorem replacing_three {z:Nat} (t:Tag z) (a:z≠3) (b:z≠1027) :
    order z 1027≤order z 3:=by
  have x:10≤order 1027 3:=by decide +kernel
  have y:order z 1027<10:=by
    apply Nat.lt_of_not_ge
    intro e
    have:= (le_order (show 10≤11 by decide) _ _).mp e
    unfold Tag at t
    omega
  have:=order_triangle z 1027 3
  omega

theorem earlier {w:Int} (old:Legal t) (fit:Fits t 11) (hw:Good 11 w)
    (m:w∈1::labels t) (s:Clean c) (nz:c.z∉1::labels t) (k:dropped q c=false) :
    order c.z.toNat w.toNat≤overlap c.z.toNat (outputs (keep q t)):=by
  have a:(w.toNat:Int)∈1::labels t:=by
    rw [Int.toNat_of_nonneg (by have:=hw.1;omega)];exact m
  rcases inputs_present (q:=q) old a with v|⟨b,pr⟩
  · exact overlap_mem v _
  by_cases e:w.toNat=1027
  · have m3:=pr e
    have u:=(keep_label old fit m3).1
    have z:=s.out.1;have w1:=hw.1
    have c3:c.z.toNat≠3:=by
      intro eq
      have h:c.z=(3:Nat):=by omega
      exact nz (List.mem_cons_of_mem _ (h.symm ▸ u))
    have c7:c.z.toNat≠1027:=by
      intro eq
      have h:c.z=w:=by omega
      exact nz (h.symm ▸ m)
    rw [e]
    exact Nat.le_trans (replacing_three (valid_tag s.out) c3 c7)
      (overlap_mem (List.mem_cons_of_mem _ m3) _)
  exact Nat.le_trans (replacing_one s k b e) (overlap_mem List.mem_cons_self _)

theorem carry_prefix (cl:Legal l) (fit:Fits l 11) (nd:Distinct l) :
    Prefix (keep q l):=by
  induction cl with
  | base=>exact .nil
  | @step c t old hx hy ok ih=>
    obtain ⟨nz,ndt⟩:=distinct_head nd
    have tail:=ih fit.tail ndt
    have s:=all_clean (.step old hx hy ok) fit nd c List.mem_cons_self
    rw [keep];cases k:dropped q c
    · exact Prefix.cons tail (earlier old fit.tail s.left hx s nz k)
        (earlier old fit.tail s.right hy s nz k)
    exact tail

#print axioms carry_ready
#print axioms carry_prefix
end LP
