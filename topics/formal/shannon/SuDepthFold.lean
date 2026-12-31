import SuDepthPacket

/-!
Two schedule reductions use the same physical operation. During
compression we only join equal arrival levels, keeping their total
capacity. In the final assembly we use the two smallest levels.
-/
namespace Shift.Positive

theorem fold_step {b cap : Nat} {a : Plan} {l r : List Packet} {p q : Packet}
    (ok : Timed cap a) (all : Bin b a l)
    (dist : (l.map Packet.pos).Nodup) (lim : cash Packet.raw l ≤ cap)
    (perm : l.Perm (p::q::r)) :
    ∃ (row : Gate × Nat) (z : Packet), Timed cap (row::a) ∧ Bin b (row::a) (z::r) ∧
      ((z::r).map Packet.pos).Nodup ∧
      (z::r).map Packet.pos ⊆ l.map Packet.pos ∧
      cash Packet.raw (z::r) = cash Packet.raw l ∧ z.level=max p.level q.level+1 := by
  have nd := (perm.map Packet.pos).nodup dist
  simp only [List.map_cons, List.nodup_cons, List.mem_cons,not_or] at nd
  have vals := cash_perm Packet.raw perm
  simp only [cash_cons] at vals
  have first := all p (perm.mem_iff.mpr (List.mem_cons_self ..))
  have second := all q (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  obtain ⟨z,row,h,t,v,g,e⟩ := joinPackets ok first second nd.1.1 (by omega)
  refine ⟨row,z,h,?_,?_,?_,?_,g⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl|hr
    · exact t
    · exact (all _ (perm.mem_iff.mpr (by simp [hr]))).mono (by
        intro u hu
        exact List.mem_cons_of_mem _ hu)
  · rw [List.map_cons,List.nodup_cons]
    exact ⟨by rcases e with e|e <;> rw [e]; exact nd.1.2; exact nd.2.1,nd.2.2⟩
  · intro i hi
    apply (perm.map Packet.pos).mem_iff.mpr
    simp only [List.map_cons,List.mem_cons] at hi ⊢
    rcases hi with hz | hr
    · exact e.elim (fun k => Or.inl (hz.trans k)) (fun k => Or.inr (Or.inl (hz.trans k)))
    · exact Or.inr (Or.inr hr)
  · rw [cash_cons]; omega

private theorem matching {l : List Packet} (h : ¬ (l.map Packet.level).Nodup) :
    ∃ p q r, l.Perm (p::q::r) ∧ p.level=q.level := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    by_cases m : p.level ∈ l.map Packet.level
    · obtain ⟨q,hq,eq⟩ := List.mem_map.mp m
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hq
      exact ⟨p,q,s++t,List.Perm.cons _ List.perm_middle,eq.symm⟩
    · obtain ⟨a,b,r,perm,eq⟩ := ih (fun t => h ⟨m,t⟩)
      exact ⟨a,b,p::r,(perm.cons p).trans
        ((List.Perm.swap _ _ _).trans (List.Perm.cons a (List.Perm.swap _ _ _))),eq⟩

private theorem compress_aux {cap b : Nat} {a : Plan} {l : List Packet}
    (fuel : Nat) (hf : l.length ≤ fuel)
    (ok : Timed cap a) (all : Bin b a l)
    (dist : (l.map Packet.pos).Nodup) (lim : cash Packet.raw l ≤ cap) :
    ∃ (c : Plan) (r : List Packet), Timed cap c ∧ a ⊆ c ∧
      c.length+r.length=a.length+l.length ∧ Bin b c r ∧
      (r.map Packet.pos).Nodup ∧ r.map Packet.pos ⊆ l.map Packet.pos ∧
      cash Packet.raw r = cash Packet.raw l ∧ cash Packet.room r = cash Packet.room l ∧
      (r.map Packet.level).Nodup := by
  induction fuel generalizing l a with
  | zero =>
    have hnil : l=[] := by simpa using hf
    subst l
    exact ⟨a,[],ok,fun _ h => h,rfl,all,dist,fun _ h => h,rfl,rfl,by simp⟩
  | succ n ih =>
    by_cases done : (l.map Packet.level).Nodup
    · exact ⟨a,l,ok,fun _ h => h,rfl,all,dist,fun _ h => h,rfl,rfl,done⟩
    obtain ⟨p,q,r,perm,eq⟩ := matching done
    obtain ⟨row,z,h,bin,nd,sub,val,lev⟩ := fold_step ok all dist lim perm
    have size := perm.length_eq
    simp only [List.length_cons] at size
    obtain ⟨c,f,tim,ac,cf,bc,df,sf,vf,rf,done'⟩ :=
      ih (l:=z::r) (by rw [List.length_cons]; omega) h bin nd (by rw [val]; exact lim)
    refine ⟨c,f,tim,fun _ hu => ac (List.mem_cons_of_mem _ hu),?_,bc,df,
      fun _ hu => sub (sf hu),vf.trans val,?_,done'⟩
    · simp only [List.length_cons] at cf; omega
    · rw [rf,cash_perm _ perm]
      simp only [cash_cons,Packet.room,lev,eq,Nat.max_self,Nat.pow_succ]
      omega

theorem compress {cap b d : Nat} {a : Plan} {l : List Packet}
    (ok : Timed cap a) (all : Bin b a l)
    (dist : (l.map Packet.pos).Nodup) (lim : cash Packet.raw l ≤ cap)
    (budget : cash Packet.room l ≤ 2^d) :
    ∃ (c : Plan) (r : List Packet), Timed cap c ∧ a ⊆ c ∧
      c.length+r.length=a.length+l.length ∧ Bin b c r ∧
      (r.map Packet.pos).Nodup ∧ r.map Packet.pos ⊆ l.map Packet.pos ∧
      cash Packet.raw r = cash Packet.raw l ∧ cash Packet.room r = cash Packet.room l ∧
      r.length ≤ d+1 := by
  obtain ⟨c,r,tim,ac,cf,bc,df,sf,vf,rf,done'⟩ :=
    compress_aux l.length (Nat.le_refl _) ok all dist lim
  refine ⟨c,r,tim,ac,cf,bc,df,sf,vf,rf,?_⟩
  have sub : r.map Packet.level ⊆ List.range (d+1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    have le := cash_le Packet.room hp
    rw [rf] at le
    exact List.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans le budget)))
  simpa using done'.length_le_of_subset sub

end Shift.Positive
