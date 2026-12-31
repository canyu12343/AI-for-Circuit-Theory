import BgScan

namespace LP
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

variable {L:Path} {H S:List Nat} {x y z:Nat}

theorem single_ok (x:Nat) (m:Optional x) : full.testBit x=true:=by
  have r:=List.all_eq_true.mp row0 x m.1.mem_odd
  simpa [m] using r

theorem single_hit (x:Nat) (o:Optional x) :
    Covered false [x] (if x=3 then 41 else 43):=by
  have ok:=check_lookup complete_catalog [] x (single_ok x o)
  simpa [need] using ok

theorem interpret (h:scan S x=true) (o:Optional x) (fresh:x∉S) :
    Covered false (x::S) (need (x::S)) ∨ Large (x::S):=by
  rw [scan,single_ok x o] at h
  simp only [Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,
    List.contains_iff_mem,decide_eq_true_eq] at h
  rcases h with (t|t)|t
  · exact (fresh t).elim
  · exact .inl (check_lookup complete_catalog S x t)
  exact .inr t

theorem pair_hit (o:Optional x) (m:y∈low) (fresh:x∉[y]) :
    Covered false [x,y] (need [x,y]) ∨ Large [x,y]:=by
  have hit:=(every_row y m).1
  exact interpret (List.all_eq_true.mp hit x o.1.mem_odd) o fresh

theorem triple_hit (o:Optional x) (a:x∈low) (b:y∈low) (c:z∈low)
    (n:[x,y,z].Nodup) :
    Covered false [x,y,z] (need [x,y,z]) ∨ Large [x,y,z]:=by
  have hit:=List.all_eq_true.mp (every_row y b).2 z c
  rw [Bool.or_eq_true_iff,beq_iff_eq] at hit
  have xy:=List.nodup_cons.mp n
  have yz:=(List.nodup_cons.mp xy.2).1
  have ne:y≠z:=fun e=>yz (List.mem_singleton.mpr e)
  exact interpret (List.all_eq_true.mp (hit.resolve_left ne) x a) o xy.1

def Alternative (L:Path) (H:List Nat) := High L H ∨ (H.Perm [3,9] ∧ Gap L 33)

theorem Alternative.perm (u:Alternative L H) (p:H.Perm S) : Alternative L S:=by
  rcases u with hi|⟨a,b⟩
  · left;rw [High,←p.length_eq];exact hi
  exact .inr ⟨p.symm.trans a,b⟩

theorem discharge (m:2≤H.length) (v:Eligible H) (r:Ready false H L)
    (p:Prefix L) (pa:(outputs L).Perm (required H))
    (hit:Covered false H (need H) ∨ Large H) : Alternative L H:=by
  rcases hit with c|c
  · have q:=c.lower r pa
    have ne:H≠[3]:=by intro h;rw [h] at m;contradiction
    rw [need,ite_eq_right ne,ite_eq_right (by omega)] at q
    split at q
    · next b=>
      refine .inr ⟨?_,q⟩
      rcases b with rfl|rfl
      · exact .refl _
      exact .swap _ _ _
    rw [Gap] at q
    left;rw [High];omega
  exact .inl (c.high v r p pa)

theorem escape (m:2≤H.length) (v:Eligible H) (nd:H.Nodup) (r:Ready false H L)
    (p:Prefix L) (pa:(outputs L).Perm (required H)) : Alternative L H:=by
  by_cases b:16≤(H.map marked).sum
  · exact .inl ((by_marks v nd b).high v r p pa)
  have h:=four_each H
  match H with
  | []=>contradiction
  | [_]=>contradiction
  | [x,y]=>
    have o:=v x List.mem_cons_self
    by_cases a:y∈low
    · exact discharge m v r p pa (pair_hit o a (List.nodup_cons.mp nd).1)
    have xlow:x∈low:=by
      simp only [List.map_cons,List.sum_cons,marked,List.map_nil,List.sum_nil] at b
      split at b <;> first | assumption | omega
    have sw:[y,x].Perm [x,y]:=.swap _ _ _
    have rv:=v.take sw
    have ns:=sw.nodup_iff.mpr nd
    have np:(outputs L).Perm (required [y,x]):=pa.trans (sw.symm.append_left T)
    exact (discharge (H:=[y,x]) (Nat.le_refl 2) rv (r.perm sw) p np
      (pair_hit (rv y List.mem_cons_self) xlow (List.nodup_cons.mp ns).1)).perm sw
  | [x,y,z]=>
    have all:x∈low ∧ y∈low ∧ z∈low:=by
      simp only [List.map_cons,List.sum_cons,marked,List.map_nil,List.sum_nil] at b
      split at b <;> split at b <;> split at b <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
    exact discharge m v r p pa (triple_hit (v x List.mem_cons_self) all.1 all.2.1 all.2.2 nd)
  | _::_::_::_::_=>
    simp only [List.length_cons] at h
    omega

#print axioms escape
end LP
