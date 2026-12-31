import ByTop
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

open WordBits.Many
variable {G:Net} {C D:Cell} {B:Int}

/-- At the hypothesized boundary tie, all but one output are large
    Mersenne coefficients, and no Mersenne gate can charge a positive delta. -/
structure Barrier (n:Nat) (u:Int) (G:Net) : Prop where
  pool:∀c∈G,c.z≠u→∃i,6≤i ∧ c.z=M i
  low:∀c∈G,∀i,c.z=M i→delta n c≤0

theorem barrier (ctx:Context a k n w G) (ha:6≤a) (lg:7≤w)
    (perm:(extras a k G).Perm [C,D]) (z:D.z=M (w-1))
    (cost:total (Context.payment a k n G w) (extras a k G)=2*w)
    (lo:∀c∈G,c.z∈targets a k→delta n c≤0) : Barrier n C.z G:=by
  have classify:∀c∈G,c.z∈targets a k ∨ c=C ∨ c=D:=by
    intro c m
    by_cases t:c.z∈targets a k
    · exact .inl t
    have mem:c∈extras a k G:=List.mem_filter.mpr ⟨m,decide_eq_true t⟩
    have:=perm.subset mem
    simp at this
    exact .inr this
  have pool:∀c∈G,c.z≠C.z→∃i,6≤i ∧ c.z=M i:=by
    intro c m ne
    rcases classify c m with t|e|rfl
    · obtain ⟨i,hi,eq⟩:=ctx.par.band t
      exact ⟨i,by have:=hi.1;omega,eq⟩
    · exact (ne (congrArg Cell.z e)).elim
    exact ⟨w-1,by omega,z⟩
  have mc:C∈G:=(List.mem_filter.mp (show C∈extras a k G from perm.symm.subset List.mem_cons_self)).1
  have md:D∈G:=(List.mem_filter.mp (show D∈extras a k G from
      perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))).1
  have mc0:(w:Int)≤Context.payment a k n G w C:=by
    obtain ⟨l,sub,_,hy,sl⟩:=pickup ctx.leg mc
    rcases List.mem_cons.mp hy with y|m
    · exact anchor_pay ctx (i:=1) mc y
    have ne:=ctx.fresh sub ((sl.map Cell.z).nodup ctx.distinct)
    obtain ⟨c,m,e⟩:=List.mem_map.mp m
    have neq:c.z≠C.z:=fun f=>ne (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,m,f⟩))
    obtain ⟨i,_,eq⟩:=pool c (sub (List.mem_cons_of_mem _ m)) neq
    exact anchor_pay ctx mc (e.symm.trans eq)
  have md0:(w:Int)≤Context.payment a k n G w D:=by
    have g:=last_not_negative (ctx.good md) (by omega) z
    rw [Context.payment,mers_book ctx z];omega
  rw [total_perm (f:=Context.payment a k n G w) perm,total_cons,total_cons,
    show total (Context.payment a k n G w) []=0 by rfl] at cost
  refine ⟨pool,?_⟩
  intro c m i eq
  rcases classify c m with t|rfl|rfl
  · exact lo c m t
  · rw [Context.payment,mers_book ctx eq] at cost;omega
  have md1:Context.payment a k n G w c≤w:=by omega
  rw [Context.payment,mers_book ctx eq] at md1;omega

theorem start_positive (g:Proper n w c) (big:1<c.z) (x:c.x=1) (y:c.y=1)
    (pool:c.z≠u→∃i,6≤i ∧ c.z=M i) (lo:∀i,c.z=M i→delta n c≤0) :
    c.z=u ∧ (u=3 ∨ PlusAux u):=by
  rcases roots_case g big x y with t|pl|⟨hp,dir⟩
  · have eq:c.z=u:=by
      by_cases ne:c.z≠u
      · obtain ⟨i,h,e⟩:=pool ne
        have:=M_eq3 (e.symm.trans t);omega
      exact Classical.byContradiction ne
    exact ⟨eq,.inl (eq.symm.trans t)⟩
  · have eq:c.z=u:=by
      by_cases ne:c.z≠u
      · obtain ⟨i,h,e⟩:=pool ne
        exact (pl.noM (by omega) e).elim
      exact Classical.byContradiction ne
    exact ⟨eq,.inr (eq ▸ pl)⟩
  have bad:=lo c.p (congrArg Cell.z dir)
  have cost:delta n c=c.p:=(congrArg (delta n) dir).trans (direct_delta g.two hp)
  omega

theorem next_positive (g:Proper n w c) (seed:u=3 ∨ PlusAux u)
    (x:c.x=1 ∨ c.x=u) (y:c.y=1 ∨ c.y=u)
    (hi:6≤i) (z:c.z=M i) : 0<delta n c:=by
  rcases seed with rfl|pl
  · rw [tiny_direct g hi z x y,direct_delta g.two (by omega)];omega
  have g1:gain n c≤1:=by
    by_cases high:2≤gain n c
    · have t:Trace c.z i:=by rw [z];exact Trace.full i
      have:=((t.drop (show 2≤i by omega)).pass g (by decide) high).mod4
      have:=pl.mod4;omega
    omega
  have l:=g.low
  rw [z,span_M (by omega)] at l;omega

theorem barrier_short (ctx:Context a k n w G) (br:Barrier n u G)
    (ok:Legal l) (sub:l.Sublist G) : l.length≤1:=by
  induction ok with
  | base=>exact Nat.zero_le _
  | @step c l old hx hy _ ih=>
    have st:l.Sublist G:=(List.Sublist.cons c (List.Sublist.refl l)).trans sub
    have short:=ih st
    cases l with
    | nil=>exact Nat.le_refl _
    | cons x l=>
      have nil:l=[]:=List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at short;omega)
      subst l
      have mx:x∈G:=st.subset List.mem_cons_self
      have mc:c∈G:=sub.subset List.mem_cons_self
      have pair:x.x=1 ∧ x.y=1:=by
        cases old with
        | step _ p q _=>exact ⟨List.mem_singleton.mp p,List.mem_singleton.mp q⟩
      obtain ⟨eq,seed⟩:=start_positive (ctx.good mx) (ctx.big mx) pair.1 pair.2 (br.pool x mx) (br.low x mx)
      have fresh:=ctx.fresh sub.subset ((sub.map Cell.z).nodup ctx.distinct)
      have ne:c.z≠u:=fun f=>fresh (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (f.trans eq.symm))))
      obtain ⟨i,hi,z⟩:=br.pool c mc ne
      have x1:c.x=1∨c.x=u:=(List.mem_cons.mp hx).imp_right (fun m=>(show c.x=x.z from List.mem_singleton.mp m).trans eq)
      have y1:c.y=1∨c.y=u:=(List.mem_cons.mp hy).imp_right (fun m=>(show c.y=x.z from List.mem_singleton.mp m).trans eq)
      have:=next_positive (ctx.good mc) seed x1 y1 hi z
      have:=br.low c mc i z;omega

#print axioms barrier
#print axioms barrier_short

end WordBits.ByCase
