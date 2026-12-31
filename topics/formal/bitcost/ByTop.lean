import ByLedger
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

open WordBits.Many
variable {G:Net} {C D:Cell} {B:Int}

/-- An increment-free maximum target must have the exceptional
    carry-saving predecessor M_(w-1). -/
theorem top_predecessor (g:Proper n w c) (lg:6≤w) (z:c.z=M w) (lo:delta n c≤0) :
    c.y=M (w-1):=by
  have low:=g.low
  rw [z,span_M (by omega)] at low
  have pg:0<gain n c:=by omega
  obtain ⟨gp,_,rule⟩:=shift_form g pg
  have small:c.p<w:=by
    by_cases gt:w≤c.p
    · have:=up gt
      have:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
      have:=g.right.1;have:=g.right.2.2;have:=g.out.1
      unfold M at z
      rcases rule with h|h <;> omega
    omega
  have cost:=g.balance
  rw [z,span_M (by omega)] at cost
  exact carry_case g (by omega) z pg (by omega)

theorem parent_not_negative (g:Proper n w c) (big:1<c.z) (y:c.y=M i) :
    0≤delta n c:=by
  by_cases neg:delta n c<0
  · obtain ⟨_,_,over,eq,_⟩:=g.negative big neg
    have cong:Cong c.p c.y c.z:=⟨c.x,by omega⟩
    rw [y] at cong
    have:=(cong.flip.low g.out big over).2
    have:=Int.mul_pos (pos c.p) (show 0<c.x from g.left.1)
    omega
  omega

theorem last_not_negative (g:Proper n w c) (lg:6≤w) (z:c.z=M (w-1)) :
    0≤delta n c:=by
  by_cases neg:delta n c<0
  · have big:1<c.z:=by have:=large (show 2≤w-1 by omega);omega
    obtain ⟨_,_,over,eq,_⟩:=g.negative big neg
    rw [z,span_M (by omega)] at over
    have:=up (show w≤c.p by omega)
    have:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
    have:=g.right.2.2;omega
  omega

theorem pickup (g:Legal G) (m:c∈G) :
    ∃l:Net, c::l⊆G ∧ Legal l ∧ c.y∈1::labels l ∧ (c::l).Sublist G:=by
  induction g with
  | base=>exact (List.not_mem_nil m).elim
  | @step v t old _ y _ ih=>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨t,fun _ a=>a,old,y,List.Sublist.refl _⟩
    obtain ⟨l,s,o,h,t⟩:=ih m
    exact ⟨l,fun _ a=>List.mem_cons_of_mem _ (s a),o,h,t.cons _⟩

variable (ctx:Context a k n w G)
include ctx

theorem mers_book (z:x=M i) : book a k n G x=0:=by
  rcases status a k n G x with e|⟨v,f⟩
  · exact e
  obtain ⟨j,_,_,_,_,_,lt,p⟩:=ctx.price f
  rw [z] at p
  have:=exclusive p (whole i)
  subst j
  omega

theorem anchor_pay (m:c∈G) (y:c.y=M i) : (w:Int)≤Context.payment a k n G w c:=by
  unfold Context.payment
  have g:=ctx.good m
  rcases status a k n G c.z with e|⟨v,f⟩
  · have:=parent_not_negative g (ctx.big m) y;omega
  obtain ⟨j,_,z,hp,cost,eq,lt,p⟩:=ctx.price f
  have cap:gain n c≤j:=by
    by_cases gt:j<gain n c
    · have py:=Pick_pass p g gt
      rw [y] at py
      have:=exclusive py (whole i)
      subst j
      obtain ⟨l,s,old,hy,sub⟩:=pickup ctx.leg m
      have nd:=(sub.map Cell.z).nodup ctx.distinct
      have ne:=ctx.later f old (fun _ e=>s (List.mem_cons_of_mem _ e)) (ctx.fresh s nd)
      exact (ne ((show c.y=v.z by omega) ▸ hy)).elim
    omega
  rw [recorded ctx f]
  have:=eq.tall hp g.out (by omega)
  have:=g.low
  omega

theorem one_odd_aux (hk:3≤k) (hw:w+2=a+2*k) (ok:Solves G (targets a k))
    (len:(extras a k G).length=2) (lo:∀c∈G,c.z∈targets a k→delta n c≤0) :
    ∃C D:Cell,(extras a k G).Perm [C,D] ∧ D.z=M (w-1):=by
  have lg:=ctx.par.large
  have oddw:=ctx.par.even
  have last:M w∈targets a k:=by
    rw [show w=a+2*(k-1) by omega]
    exact index_mem (by omega)
  obtain ⟨c,m,z⟩:=List.mem_map.mp (covered ctx.par ok last)
  have y:=top_predecessor (ctx.good m) (by omega) z (lo c m (z.symm ▸ last))
  have py:=prev ctx.leg m
  rw [y] at py
  have y0:M (w-1)≠1:=by intro e;have:=M_eq1 e;omega
  have yt:M (w-1)∉targets a k:=by
    intro t
    obtain ⟨i,hi,eq⟩:=ctx.par.band t
    have:=M_inj eq;have:=hi.2.2;omega
  obtain ⟨D,md,dz⟩:=List.mem_map.mp ((List.mem_cons.mp py).resolve_left y0)
  have ex:D∈extras a k G:=List.mem_filter.mpr ⟨md,decide_eq_true (dz.symm ▸ yt)⟩
  obtain ⟨u,v,eq⟩:=List.append_of_mem ex
  rw [eq,List.length_append,List.length_cons] at len
  rw [eq]
  have h:u.length+v.length=1:=by omega
  by_cases nil:u=[]
  · subst u
    obtain ⟨C,rfl⟩:=List.length_eq_one_iff.mp (show v.length=1 by simp at h;omega)
    exact ⟨C,D,List.Perm.swap _ _ _,dz⟩
  have un:u.length≠0:=fun z=>nil (List.eq_nil_of_length_eq_zero z)
  obtain ⟨C,rfl⟩:=List.length_eq_one_iff.mp (show u.length=1 by omega)
  have v0:=List.eq_nil_of_length_eq_zero (show v.length=0 by simp at h;omega)
  subst v
  exact ⟨C,D,List.Perm.refl _,dz⟩

#print axioms anchor_pay
#print axioms one_odd_aux

end WordBits.ByCase
