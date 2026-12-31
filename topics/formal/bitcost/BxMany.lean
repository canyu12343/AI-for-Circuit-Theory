import BxOrder
namespace WordBits
def tariff (n:Nat) (b:Int) (c:Cell) := b+delta n c

namespace Many
set_option maxHeartbeats 1600000
variable {a k n w:Nat} {b:Int} {G l:Net} {x:Int}

namespace Context
variable (ctx:Context a k n w G)
include ctx

theorem no_target (h:x∈targets a k) : book a k n G x=0:=by
  rcases status a k n G x with z|⟨v,f⟩
  · exact z
  exact ((ctx.hidden f).2.2 h).elim

theorem payments (l:Net) (b:Int) :
    total (payment a k n G b) (extras a k l)+(desired a k l).length*b+
     ((labels l).map (book a k n G)).sum ≤
    total (tariff n b) l + total (expense a k n) l:=by
  induction l with
  | nil=>simp [labels,total,extras,desired]
  | cons c t ih=>
    rw [show labels (c::t)=c.z::labels t by rfl,List.map_cons,List.sum_cons,
      total_cons (tariff n b),total_cons (expense a k n),tariff,expense]
    by_cases hz:c.z∈targets a k
    · have h:desired a k (c::t)=c::desired a k t:=by simp [desired,hz]
      rw [target _ _ _ hz,h,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,ctx.no_target hz]
      simp only [hz,true_and]
      split <;> omega
    have h:desired a k (c::t)=desired a k t:=by simp [desired,hz]
    rw [extra _ _ _ hz,h,total_cons,payment]
    split <;> omega

theorem top (o:Solves G (targets a k)) (hb:(w:Int)≤b) (len:k+2≤G.length) :
    ((k:Int)+2)*b≤total (tariff n b) G:=by
  have count:=number ctx.par o ctx.distinct
  have:=balanced a k G
  have:=ctx.reserve ctx.leg (fun _ h=>h) ctx.distinct hb (by omega)
  have p:=ctx.payments G b
  rw [count] at p
  have:=ctx.covered_all
  rw [Int.add_mul]
  omega

end Context

theorem lower (v:Valid a k) (two:2≤n) (hn:w≤n) (hb:(w:Int)≤b)
    (sol:Solves l (targets a k)) (fit:Fits l w) (nd:(1::labels l).Nodup) (len:k+2≤l.length) :
    ((k:Int)+2)*b≤total (tariff n b) l:=
  Context.top ⟨v,hn,two,nd,sol.1,fit⟩ sol hb len

#print axioms lower
end Many
end WordBits
