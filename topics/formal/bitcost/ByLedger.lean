import ByExact
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

open WordBits.Many
variable {G:Net} {C D:Cell} {B:Int}

/-- Recover the positive target increments discarded by the weak
    multiple-auxiliary lower bound. -/
def spill (a k n:Nat) (c:Cell) : Int:=
  if c.z∈targets a k then max (delta n c) 0 else 0

theorem spill_nn (a k n:Nat) (l:Net) : 0≤total (spill a k n) l:=by
  induction l with
  | nil=>exact Int.le_refl _
  | cons c l ih=>
    rw [total_cons,spill]
    split <;> omega

theorem spill_zero (lim:total (spill a k n) l≤0) (m:c∈l) (tg:c.z∈targets a k) :
    delta n c≤0:=by
  induction l with
  | nil=>exact (List.not_mem_nil m).elim
  | cons f l ih=>
    have:=spill_nn a k n l
    rw [total_cons,spill] at lim
    rcases List.mem_cons.mp m with rfl|m
    · rw [ite_eq_left tg] at lim;omega
    exact ih (by split at lim <;> omega) m

variable (ctx:Context a k n w G)
include ctx

theorem excess (m:c∈G) : 0<Context.payment a k n G w c:=by
  have g:=ctx.good m
  unfold Context.payment
  rcases status a k n G c.z with z|⟨v,r⟩
  · have l:2≤w:=by have:=(g.out.range (ctx.big m)).2.2;omega
    have:=tariff_pos g l (Int.le_refl _)
    unfold tariff at this;omega
  obtain ⟨i,_,_,hp,cost,eq,lt,_⟩:=ctx.price r
  have:=eq.tall hp g.out (by omega)
  have:=g.low;have:=g.p;have:=g.gain_le
  rw [recorded ctx r]
  omega

theorem third (ok:Legal l) (sub:l⊆G) (nd:(labels l).Nodup)
    (more:3≤(extras a k l).length) :
    2*(w:Int)<total (Context.payment a k n G w) (extras a k l):=by
  induction ok with
  | base=>simp [extras] at more
  | @step c l old _ _ _ ih=>
    have st:l⊆G:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    have nt:=(List.nodup_cons.mp nd).2
    by_cases tg:c.z∈targets a k
    · rw [target _ _ _ tg] at more ⊢
      exact ih st nt more
    rw [extra _ _ _ tg,List.length_cons] at more
    rw [extra _ _ _ tg,total_cons]
    have:=ctx.reserve old st nt (Int.le_refl _) (by omega)
    have:=excess ctx (c:=c) (sub List.mem_cons_self)
    omega

theorem full_payments (l:Net) :
    total (Context.payment a k n G w) (extras a k l)+(desired a k l).length*(w:Int)+
      ((labels l).map (book a k n G)).sum+total (spill a k n) l =
    total (tariff n w) l + total (expense a k n) l:=by
  induction l with
  | nil=>simp [labels,total,extras,desired]
  | cons c t ih=>
    rw [show labels (c::t)=c.z::labels t by rfl,List.map_cons,List.sum_cons,
      total_cons (tariff n w),total_cons (expense a k n),total_cons (spill a k n),tariff,expense,spill]
    by_cases hz:c.z∈targets a k
    · have h:desired a k (c::t)=c::desired a k t:=by simp [desired,hz]
      rw [target _ _ _ hz,h,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,ctx.no_target hz]
      simp only [hz,true_and,ite_true]
      split <;> omega
    have h:desired a k (c::t)=desired a k t:=by simp [desired,hz]
    rw [extra _ _ _ hz,h,total_cons,Context.payment]
    simp only [hz,false_and,ite_false]
    omega

theorem parity_split (ok:Solves G (targets a k)) (len:k+2≤G.length)
    (under:total (tariff n w) G≤priceS w k w) :
    (extras a k G).length=2 ∧ total (Context.payment a k n G w) (extras a k G)=2*w ∧
      ∀c∈G,c.z∈targets a k→delta n c≤0:=by
  have count:=number ctx.par ok ctx.distinct
  have:=balanced a k G
  have low:=ctx.reserve ctx.leg (fun _ h=>h) ctx.distinct (Int.le_refl _) (by omega)
  have p:=full_payments ctx G
  rw [count] at p
  have:=ctx.covered_all
  have:=spill_nn a k n G
  rw [priceS,Int.add_mul,Int.one_mul] at under
  have cut:total (spill a k n) G≤0:=by omega
  have high:=(show total (Context.payment a k n G w) (extras a k G)≤2*w by omega)
  refine ⟨?_,by omega,fun _ m h=>spill_zero cut m h⟩
  by_cases gt:3≤(extras a k G).length
  · have:=third ctx ctx.leg (fun _ h=>h) ctx.distinct gt;omega
  omega

#print axioms parity_split

end WordBits.ByCase
