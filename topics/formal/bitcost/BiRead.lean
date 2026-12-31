import BiTrace
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

def Block (h:Int) (c:Cell) :=
  (0<c.p ∧ c.r=0 ∧ c.y=h ∧ c.x∈pool ∧
   ((c.op=.minusL ∧ h=2^c.p*c.x+c.z) ∨ (c.op=.minusR ∧ h=2^c.p*c.x-c.z))) ∨
  (c.p=0 ∧ 0<c.r ∧ ∃u∈pool,h=2^c.r*c.z+u ∨ h=2^c.r*c.z-u)

structure Read (a c:Cell):Prop where
  z:c.z∈filter15
  nx:c.z≠a.x
  ny:c.z≠a.y
  block:Block a.z c

theorem Outlier.read (o:Outlier l a) (m:c∈l) (u:reads a.z c) : Read a c:=by
  obtain ⟨⟨mode,_,odd,eq⟩,x,y,z,nx,ny⟩:=inputs o.ok o.distinct m
  have ne:c.z≠a.z:=by rcases u with e|e <;>omega
  have g:=o.label z ne
  obtain ⟨dx,dy⟩:=no_return o.ok o.distinct m o.mem u
  refine ⟨g,dx,dy,?_⟩
  have big:=o.high
  obtain ⟨l₁,_,l₂,_⟩:=small (target g)
  have posx:0<c.x:=by
    by_cases h:c.x=a.z
    · omega
    have:=(small (o.inPool x h)).1;omega
  have posy:0<c.y:=by
    by_cases h:c.y=a.z
    · omega
    have:=(small (o.inPool y h)).1;omega
  rcases mode with ⟨p,r⟩|⟨p,r⟩
  · have sy:c.y≤a.z:=by
      by_cases h:c.y=a.z
      · omega
      have:=(small (o.inPool y h)).2.2.1;omega
    have large:=Int.mul_le_mul_of_nonneg_right (WordBits.up p) (Int.le_of_lt posx)
    rw [r,Int.pow_zero,Int.one_mul] at eq
    have ex:c.x≠a.z:=by
      intro h
      cases op:c.op <;> rw [op,Op.apply] at eq <;>omega
    have ey:=u.resolve_left ex
    left
    refine ⟨p,r,ey,o.inPool x ex,?_⟩
    cases op:c.op <;>rw [op,Op.apply] at eq
    · omega
    · exact .inr ⟨rfl,by omega⟩
    exact .inl ⟨rfl,by omega⟩
  rw [p,Int.pow_zero,Int.one_mul] at eq
  have q:=Int.mul_pos (pos c.r) (show 0<c.z by omega)
  have same:(c.x=a.z ∧ c.y=a.z)→False:=by
    rintro ⟨ex,ey⟩
    rw [ex,ey] at eq
    cases op:c.op <;>rw [op,Op.apply] at eq
    · have od:=o.ok
      have odda: a.z%2=1:=(inputs od o.distinct o.mem).1.2.2.1
      have even:(2:Int)^1*a.z=2^c.r*c.z:=by omega
      exact ne (odd_cancel odda odd even).2.symm
    · omega
    omega
  right
  refine ⟨p,r,?_⟩
  rcases u with ex|ey
  · have other:=o.inPool y (fun ey=>same ⟨ex,ey⟩)
    have:=(small other).2.2.1
    refine ⟨c.y,other,?_⟩
    cases op:c.op <;>rw [op,Op.apply] at eq <;>omega
  have other:=o.inPool x (fun ex=>same ⟨ex,ey⟩)
  have:=(small other).2.2.1
  refine ⟨c.x,other,?_⟩
  cases op:c.op <;>rw [op,Op.apply] at eq <;>omega

theorem Read.equation (r:Read a c) :
    ∃p:Nat, ∃d∈pool,∃e∈pool,(c.z=d ∨ c.z=e) ∧
      (a.z=2^p*d+e ∨ a.z=2^p*d-e):=by
  rcases r.block with ⟨_,_,_,x,R⟩|⟨_,_,w,u,e⟩
  · exact ⟨c.p,c.x,x,c.z,target r.z,.inr rfl,R.imp And.right And.right⟩
  exact ⟨c.r,c.z,target r.z,w,u,.inl rfl,e⟩

theorem Read.discount (r:Read a c) (g:Up a) (large:8≤b)
    (form:a.z=2^a.p*a.x+a.y) (disc:b+span a.y≤(a.p:Int)) : b≤15:=by
  obtain ⟨p,d,md,e,me,z,fg⟩:=r.equation
  have smallp:p≤span a.y+4:=by
    rcases fg with add|sub
    · have ne:a.y≠e:=by
        intro same
        have same1:2^a.p*a.x=2^p*d:=by omega
        have same2:=(odd_cancel (small g.x).2.1 (small md).2.1 same1).2
        have:=r.nx;have:=r.ny
        omega
      have:=gap g.y me ne
      have:=v_pair (form.symm.trans add)
      omega
    have q:2^a.p*a.x+a.y=2^p*d+ -e:=by omega
    have:=(pair_check g.y me).2
    have:=v_pair q
    omega
  have top:(2:Int)^a.p≤a.z:=by
    have a₁:=Int.mul_le_mul_of_nonneg_left (small g.x).1 (Int.le_of_lt (pos a.p))
    have a₂:=(small g.y).1
    omega
  have ui:=(small md).2.2.1
  have ud:=Int.mul_le_mul_of_nonneg_left ui (Int.le_of_lt (pos p))
  have pe:=pos p
  have le:=(small me).2.2.1
  have ge:=(small me).1
  apply Int.le_of_not_gt
  intro bad
  have cap:=WordBits.up (show p+12≤a.p by omega)
  rw [Int.pow_add] at cap
  omega

end LP.Wide
