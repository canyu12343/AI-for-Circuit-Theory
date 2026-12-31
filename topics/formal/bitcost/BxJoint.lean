import BxFirst
namespace WordBits.Many
set_option maxHeartbeats 1700000
variable {a k n w i j p:Nat} {x y:Int} {u v d c:Cell} {G:Net}

theorem rise (gx:Good w x) (hx:1<x) (hi:2^p≤x) : p<span x:=by
  rcases Nat.lt_or_ge p (span x) with h|h
  · exact h
  have:=up h
  have:=(gx.range hx).2.1
  omega

namespace Context
variable (ctx:Context a k n w G)
include ctx

theorem loss (f:First a k n G u) (r:Next a k n G u v) (neg:delta n v<0) :
    book a k n G u.z ≤ delta n u+delta n v:=by
  have m:=(r.before.resolve_left (negative_parent ctx r.mem (ctx.big r.mem) neg))
  have ou:=ctx.good f.mem
  have ov:=ctx.good r.mem
  obtain ⟨_,_,over,eq,cost⟩:=ov.negative (ctx.big r.mem) neg
  rw [m] at eq
  have gz:Cong v.p u.z v.z:=⟨v.x,by omega⟩
  have tall:=rise (p:=v.p) ou.out (ctx.big f.mem) (by
    have:=Int.mul_le_mul_of_nonneg_left ov.left.1 (Int.le_of_lt (pos v.p))
    have:=ov.out.1;omega)
  have floor:=ou.low
  rcases status a k n G u.z with z|⟨d,bill⟩
  · by_cases sm:gain n u≤span v.z
    · omega
    obtain ⟨j,ej⟩:=root ctx f.anchor
    have si:=Cong.pass ou (by omega)
    rw [ej] at si
    have tie:=(gz.flip.cut (Nat.min_le_left v.p (gain n u))).step (si.cut (Nat.min_le_right _ _))
    have e:=(tie.low ov.out (ctx.big r.mem) (by omega)).2
    exact (r.free ((show u.y=v.z by omega) ▸ f.anchor)).elim
  obtain ⟨i,_,e,hi,pay,cong,lt,pick⟩:=ctx.price bill
  have gu:=ctx.small_shift f pick (by have:=f.avoid d bill;omega)
  have other:v.z≠M i:=by
    intro eq
    apply r.free
    rw [eq,←e]
    exact List.mem_cons_of_mem _ bill.label
  rcases Nat.le_total v.p d.p with lo|lo
  · have tie:=gz.flip.step (cong.cut lo)
    exact (other (tie.low ov.out (ctx.big r.mem) over).2).elim
  have tie:=(gz.flip.cut lo).step cong
  have:=tie.tall hi ov.out other
  rw [recorded ctx bill]
  omega

theorem priority (f:First a k n G u) (r:Next a k n G u v)
    (bill:Flag a k n G v.z d) :
    book a k n G u.z+book a k n G v.z ≤ delta n u+delta n v:=by
  have ou:=ctx.good f.mem
  have ov:=ctx.good r.mem
  obtain ⟨i,_,e,hi,pay,cong,lt,pick⟩:=ctx.price bill
  have vt:=cong.tall hi ov.out (by omega)
  have vl:=ov.low
  rw [recorded ctx bill]
  rcases (show gain n v≤i ∨ i<gain n v by omega) with lo|gt
  · have:=ctx.first_free f;omega
  obtain ⟨l1,l2⟩:=r.avoid _ bill
  have tied:=Cong.pass ov (by omega)
  have pk:=marked pick tied gt
  have par:v.y=u.z:=r.before.resolve_left fun z=>by have:=tag ctx z pk;omega
  rw [par] at tied pk
  have gu:=ctx.small_shift f pk (by omega)
  have ul:=ou.low
  have zero:book a k n G u.z=0:=by
    rcases status a k n G u.z with z|⟨c,rc⟩
    · exact z
    obtain ⟨t,_,e',_,_,_,_,p'⟩:=ctx.price rc
    have cv:=uniform ctx.distinct rc.mem bill.mem (by rw [e',exclusive p' pk,←e])
    have:=rc.parent
    have:=bill.parent
    have:=r.apart
    subst c
    omega
  have diff:u.z≠M i:=by
    intro eq
    apply f.free
    rw [eq,←e]
    exact List.mem_cons_of_mem _ bill.label
  have cross:=(tied.flip.cut (Nat.min_le_left (gain n v) d.p)).step (cong.cut (Nat.min_le_right _ _))
  have:=cross.tall (by omega) ou.out diff
  by_cases neg:delta n v<0
  · obtain ⟨_,_,_,sub,_⟩:=ov.negative (ctx.big r.mem) neg
    have large:=rise (p:=v.p) ou.out (ctx.big f.mem) (by
      have:=Int.mul_le_mul_of_nonneg_left ov.left.1 (Int.le_of_lt (pos v.p))
      have:=ov.out.1;omega)
    have:=ov.gain_le;omega
  omega

theorem pair (f:First a k n G u) (r:Next a k n G u v) :
    book a k n G u.z+book a k n G v.z≤delta n u+delta n v:=by
  rcases status a k n G v.z with z|⟨d,bill⟩
  · by_cases neg:delta n v<0
    · have:=ctx.loss f r neg;omega
    have:=ctx.first_free f
    omega
  exact ctx.priority f r bill

end Context
#print axioms Context.pair
end WordBits.Many
