import BiErase
import BiWarning
import BiPadded

/- There is no distinctness condition in Allowed, Full or Achieves26.
   For 26 gates the cost of repeated labels is handled by deletion.
   For 27 gates the literal formula without lower caps is unbounded. -/
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

open WordBits.ByCase
variable {n:Nat} {u:Int→Nat}

structure Full (b:Int) (f:Cell→Int):Prop where
  distinct:Frontier b f
  all:∀l,Allowed l→Outcome b f l
  duplication:∀l,Allowed l→¬(1::labels l).Nodup→
    l.length=26 ∧ 26*b+54≤total f l ∧ (∀c∈l,b-5≤f c)

theorem full (r:Frontier b f) (q:∀l,PoolRate b f l) : Full b f:=by
  refine ⟨r,?_,fun t s d=>duplicate_bound s d (q t)⟩
  intro t s
  by_cases nd:(1::labels t).Nodup
  · exact r.all _ ⟨s.1,nd,s.2⟩
  exact duplicates s nd (q t)

theorem Feasible26.allowed (s:Feasible26 l) : Allowed l:=⟨s.1,s.2.2⟩

def Achieves26 (v:Int) (f:Cell→Int) : Prop :=
  (∀l,Allowed l→l.length=26→v≤total f l) ∧
  (∃l,Allowed l ∧ l.length=26 ∧ total f l=v)

theorem Full.minimum (r:Full b f) :
    (∀l,Allowed l→min (25*b+59) (26*b+42)≤total f l) ∧
    (∃l,Allowed l ∧ total f l=min (25*b+59) (26*b+42)) ∧
    (∀l,Allowed l→l.length=26→Used l→Exact26 b f l) ∧
    Allowed lp26 ∧ lp26.length=26 ∧ Used lp26 ∧ total f lp26=26*b+42 ∧ Depth lp26 6:=by
  obtain ⟨_,⟨t,s,eq⟩,_,fe,tail⟩:=r.distinct.minimum
  exact ⟨fun l a=>(r.all l a).budget,⟨t,s.allowed,eq⟩,
    fun l a=>(r.all l a).used,fe.allowed,tail⟩

theorem Full.any (r:Full b f) (a:Any26 b d f) :
    Achieves26 (min (25*b+59+d) (26*b+42)) f:=by
  obtain ⟨lo,⟨t,s,len,c⟩⟩:=a
  refine ⟨?_,⟨t,s.allowed,len,c⟩⟩
  intro l g k
  by_cases nd:(1::labels l).Nodup
  · exact lo _ ⟨g.1,nd,g.2⟩ k
  have:=(r.duplication _ g nd).2.1
  omega

theorem Full.regular (r:Full b f)
    (tight:∀l,Feasible26 l→l.length=26→Exact26 b f l) :
    Achieves26 (26*b+42) f ∧ ∀l,Allowed l→l.length=26→Exact26 b f l:=by
  have t (l:Net) (g:Allowed l) (k:l.length=26) : Exact26 b f l:=by
    by_cases nd:(1::labels l).Nodup
    · exact tight _ ⟨g.1,nd,g.2⟩ k
    have:=(r.duplication _ g nd).2.1
    exact ⟨by omega,fun _=>by omega⟩
  have z:=r.distinct.middle
  exact ⟨⟨fun _ g k=>(t _ g k).1,
    ⟨lp26,⟨z.feasible.1,Nat.le_of_eq z.len⟩,z.len,z.bill⟩⟩,t⟩

theorem precise (s:Scale n u) (x:c.x∈pool) (y:c.y∈pool) (z:c.z∈pool) :
    metric n u b c=b+offset c:=by
  rw [metric,s.poolEq _ x,s.poolEq _ y,s.poolEq _ z,offset,normalCarry]
  split <;>split <;>omega

theorem pool_near (h:8≤n) (ok:c.ok) (x:c.x∈pool) (y:c.y∈pool) (z:c.z∈pool)
    (op:c.op=.plus) : c.p<msb n c.y:=by
  have lim:=(low_gain ok x y z).1 op
  rw [(msb_scale (n:=n) (by omega)).poolEq _ y];omega

theorem pool_charge (h:8≤n) (g:AddRight n b f) (t:Net) : PoolRate b f t:=by
  intro c _ ok x y z
  have fee:=g.1 c
  have k:c.op≠.plus ∨ c.p≤msb n c.y:=by
    by_cases op:c.op=.plus
    · exact .inr (Nat.le_of_lt (pool_near h ok x y z op))
    exact .inl op
  rw [as_cutless k,←as_metric,precise (msb_scale (by omega)) x y z] at fee
  exact fee

theorem pool_appendix (h:8≤n) (g:AppendixRight n f) (t:Net) : PoolRate n f t:=by
  intro c _ ok x y z
  have fee:=g.1 c
  have k:¬(c.op=.plus ∧ msb n c.y≤c.p):=by
    rintro ⟨op,p⟩
    have:=pool_near h ok x y z op
    omega
  rw [appendix,ite_eq_right k,←as_metric,precise (msb_scale (by omega)) x y z] at fee
  exact fee

theorem pool_active (h:8≤n) (t:Net) : PoolRate n (activeCharge n) t:=by
  have q:=pool_appendix (f:=appendix n) h ⟨fun _=>Int.le_refl _,fun _ _=>rfl⟩ t
  exact fun c m ok x y z=>Int.le_trans (q c m ok x y z) (active_floor n ok)

theorem pool_signed (n:Nat) (t:Net) : PoolRate n (signedCharge n) t:=by
  intro c _ _ _ _ _
  rw [signedCharge];split <;>omega

theorem pool_j (h:8≤n) (t:Net) : PoolRate n (jCharge n) t:=by
  intro c _ _ x y z
  rw [←precise (msb_scale (n:=n) (by omega)) x y z]
  exact j_metric _ _

theorem pool_pad (h:8≤n) (a:Allowed l) (r:Loose.Realized n u f l) : PoolRate n f l:=by
  have low {x:Int} (m:x∈1::labels l):msb n x≤u x+1:=
    cap_le (r.2.1 _ m) (by omega)
  intro c m ok x y z
  have bill:=Loose.cost_lower (r.2.2 c m)
  obtain ⟨_,mx,my,mz⟩:=allowed_inputs a.1.1 m
  have X:=low mx
  have Y:=low my
  have Z:=low (List.mem_cons_of_mem _ mz)
  have k:¬Loose.long u c:=by
    rintro ⟨op,p⟩
    have:=pool_near h ok x y z op
    omega
  have g:=Loose.short_limit k
  rw [←precise (msb_scale (n:=n) (by omega)) x y z,metric]
  rw [Loose.padCost,Loose.padCarry] at bill
  split <;>split at bill <;>omega

#print axioms Full.minimum
end LP.Wide
