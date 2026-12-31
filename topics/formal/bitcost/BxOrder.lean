import BxCover
namespace WordBits.Many
set_option maxHeartbeats 1800000
variable {a k n w:Nat} {x y b:Int} {u v c:Cell} {l G:Net}

theorem dichotomy (h:x∈1::labels l) (a k:Nat) :
    x∈1::targets a k ∨ x∈labels (extras a k l):=by
  rcases List.mem_cons.mp h with rfl|h
  · exact .inl List.mem_cons_self
  obtain ⟨d,m,rfl⟩:=List.mem_map.mp h
  by_cases z:d.z∈targets a k
  · exact .inl (List.mem_cons_of_mem _ z)
  exact .inr (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨m,decide_eq_true z⟩,rfl⟩)

namespace Context
variable (ctx:Context a k n w G)
include ctx

theorem fresh (sub:c::l⊆G) (nd:(labels (c::l)).Nodup) : c.z∉1::labels l:=by
  have:=ctx.big (sub List.mem_cons_self)
  exact fun h=> (List.nodup_cons.mp nd).1 ((List.mem_cons.mp h).resolve_left (by omega))

theorem first (ok:Legal l) (sub:l⊆G) (nd:(labels l).Nodup)
    (eq:extras a k l=[u]) : First a k n G u ∧ u∈l:=by
  induction ok with
  | base=>simp [extras] at eq
  | @step c l o _ hy _ ih=>
    have st:l⊆G:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    by_cases target0:c.z∈targets a k
    · rw [target _ _ _ target0] at eq
      obtain ⟨f,m⟩:=ih st (List.nodup_cons.mp nd).2 eq
      exact ⟨f,List.mem_cons_of_mem _ m⟩
    rw [extra _ _ _ target0] at eq
    obtain ⟨rfl,empty⟩:=List.cons.inj eq
    have m:c∈G:=sub List.mem_cons_self
    have big:=ctx.big m
    have anchor: c.y∈1::targets a k:=by
      rcases dichotomy hy a k with h|h
      · exact h
      rw [empty] at h
      exact (List.not_mem_nil h).elim
    exact ⟨⟨⟨m,fun h=>target0 ((List.mem_cons.mp h).resolve_left (by omega))⟩,anchor,
      fun _ f e=>ctx.later f o st (ctx.fresh sub nd) (e.symm ▸ hy)⟩,List.mem_cons_self⟩

theorem second (o:Legal l) (sub:v::l⊆G) (nd:(labels (v::l)).Nodup)
    (y:v.y∈1::labels l) (nv:v.z∉targets a k) (eq:extras a k l=[u]) :
    First a k n G u ∧ Next a k n G u v:=by
  have m:v∈G:=sub List.mem_cons_self
  have big:=ctx.big m
  have st:l⊆G:=fun _ m=>sub (List.mem_cons_of_mem _ m)
  obtain ⟨f,mu⟩:=ctx.first o st (List.nodup_cons.mp nd).2 eq
  have b:v.y∈1::targets a k ∨ v.y=u.z:=by
    rcases dichotomy y a k with h|h
    · exact .inl h
    rw [eq] at h
    exact .inr (List.mem_singleton.mp h)
  have fresh:=ctx.fresh sub nd
  refine ⟨f,⟨⟨m,fun h=>nv ((List.mem_cons.mp h).resolve_left (by omega))⟩,b,?_,?_⟩⟩
  · intro d bill
    have never:=ctx.later bill o st fresh
    exact ⟨fun e=>never (e.symm ▸ prev o mu),fun e=>never (e.symm ▸ y)⟩
  intro h
  exact fresh (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,mu,h⟩))

noncomputable def payment (a k n:Nat) (G:Net) (b:Int) (c:Cell) := b+delta n c-book a k n G c.z

theorem reserve (ok:Legal l) (sub:l⊆G) (nd:(labels l).Nodup)
    (hb:(w:Int)≤b) (two:2≤(extras a k l).length) :
    2*b≤total (payment a k n G b) (extras a k l):=by
  induction ok with
  | base=>simp [extras] at two
  | @step c l old _ y _ ih=>
    have st:l⊆G:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    have nt:=(List.nodup_cons.mp nd).2
    by_cases tg:c.z∈targets a k
    · rw [target _ _ _ tg] at two ⊢
      exact ih st nt two
    rw [extra _ _ _ tg,List.length_cons] at two
    rw [extra _ _ _ tg,total_cons,payment]
    by_cases large:2≤(extras a k l).length
    · have:=ih st nt large
      have:=ctx.helper_nn (sub List.mem_cons_self) hb
      omega
    have one:(extras a k l).length=1:=by omega
    obtain ⟨u,eu⟩:=List.length_eq_one_iff.mp one
    obtain ⟨f,r⟩:=ctx.second old sub nd y tg eu
    have:=ctx.pair f r
    rw [eu,total_cons,payment,show total (payment a k n G b) []=0 by rfl]
    omega

end Context
#print axioms Context.reserve
end WordBits.Many
