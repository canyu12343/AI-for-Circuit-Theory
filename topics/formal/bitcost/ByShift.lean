import ByMersenne
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}


def Other (u:Int):Prop:=∀i:Nat,u≠M i

theorem Other.three (o:Other u) : u≠3:=o 2

theorem Other.one (o:Other u) : u≠1:=o 1

theorem join (i j:Nat) : M i+2^i*M j=M (i+j):=by
  rw [M,M,M,Int.pow_add,Int.mul_sub,Int.mul_one];omega

theorem shift_form (g:Proper n w c) (pos:0<gain n c) :
    gain n c=c.p ∧ c.r=0 ∧ ((c.op=.plus ∧ c.z=c.y+2^c.p*c.x) ∨
      (c.op=.minusL ∧ c.y=c.z+2^c.p*c.x)):=by
  have le:=g.gain_le
  have r:c.r=0:=by rcases g.ok.1 with f|f <;> omega
  have eq:=g.ok.2.2.2
  rw [r,Int.pow_zero,Int.one_mul] at eq
  cases s:c.op with
  | plus=>
    rw [s,Op.apply] at eq
    exact ⟨g.gain_plus s,r,.inl ⟨rfl,by omega⟩⟩
  | minusR=>simp [gain,s] at pos
  | minusL=>
    rw [s,Op.apply] at eq
    exact ⟨by rw [gain,s],r,.inr ⟨rfl,by omega⟩⟩

theorem pool_coeff (p:InPool a x) : ∃j,x=M j:=by
  rcases p with h|⟨j,_,h⟩
  · exact ⟨1,h⟩
  exact ⟨j,h⟩

theorem target_exact_price (q:Tight a n w u (c::l) d) (hi:InBand a i) (out:c.z=M i)
    (pg:0<gain n c) : delta n c=(i:Int)-gain n c:=by
  have g:=q.toClean.step.1
  have lg:=q.high;have:=hi.1
  have par:¬OddAux c.y:=by
    by_cases ne:c.y≠u
    · exact pool_regular (q.toClean.tail.node q.toClean.step.2.2.1 ne)
    rw [Classical.byContradiction ne]
    exact q.regular
  have low:=regular_price g (by omega) hi.2.2 out pg par
  have eq:=g.balance
  rw [out,span_M (by omega)] at eq
  unfold carry at eq;split at eq <;> omega

theorem expensive_or_anchor (q:Tight a n w u (c::l) d) (hi:InBand a i)
    (out:c.z=M i) (pg:2≤gain n c) (ne:c.y≠u) :
    c.x=u ∧ ∃j,InBand a j ∧ c.y=M j ∧ (2^c.p*c.x=M i-M j ∨ 2^c.p*c.x=M j-M i):=by
  obtain ⟨g,hx,hy,fresh⟩:=q.toClean.step
  obtain ⟨_,_,rule⟩:=shift_form g (by omega)
  have h:=q.toClean.tail
  have lg:=q.high;have:=hi.1
  have y0:Trace c.y 2:=by
    have tr:Trace c.z i:=by rw [out];exact Trace.full i
    exact (tr.drop (by omega)).pass g (by decide) pg
  obtain r|⟨j,hj,y⟩:=h.node hy ne
  · have:=y0.mod4;omega
  have xu:c.x=u:=by
    by_cases nx:c.x≠u
    · have dir:=forced (by omega) hi (h.node hx nx) (h.node hy ne) (fun e=>fresh (e.symm ▸ hx)) g.ok out
      have zero:gain n c=0:=by rw [dir];rfl
      omega
    exact Classical.byContradiction nx
  exact ⟨xu,j,hj,y,by rcases rule with f|f <;> omega⟩

theorem right_other (q:Tight a n w u (c::l) d) (o:Other u) (hi:InBand a i)
    (out:c.z=M i) (pg:2≤gain n c) : c.y=u:=by
  by_cases ne:c.y≠u
  · obtain ⟨x,j,_,_,rule⟩:=expensive_or_anchor q hi out pg ne
    have g:=q.toClean.step.1
    rcases rule with f|f
    · obtain ⟨b,_,e,_⟩:=diff_index g.left.2.1 g.left.1 f
      exact (o b (x.symm.trans e)).elim
    obtain ⟨b,_,e,_⟩:=diff_index g.left.2.1 g.left.1 f
    exact (o b (x.symm.trans e)).elim
  exact Classical.byContradiction ne

theorem nonzero (q:Tight a n w u (c::l) d) (o:Other u) (ne:c.z≠u) :
    delta n c≠0:=by
  intro zero
  obtain ⟨i,hi,out⟩:=q.pool List.mem_cons_self ne
  obtain ⟨g,hx,_,_⟩:=q.toClean.step
  have low:=g.low
  have lg:=q.high;have:=hi.1
  rw [out,span_M (by omega)] at low
  have y:=right_other q o hi out (by omega)
  have price:=target_exact_price q hi out (by omega)
  obtain ⟨gp,_,rule⟩:=shift_form g (by omega)
  have pi:c.p=i:=by omega
  have posx:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
  have py:=g.right.1
  rcases rule with ⟨_,eq⟩|⟨_,eq⟩
  · rw [pi] at posx eq;unfold M at out;omega
  have nux:c.x≠u:=by
    have:=Int.mul_le_mul_of_nonneg_right (up (Nat.zero_le c.p)) (Int.le_of_lt (show 0<c.x from g.left.1))
    have:=g.out.1;omega
  obtain ⟨j,ej⟩:=pool_coeff (q.toClean.tail.node hx nux)
  rw [out,pi,ej,join,y] at eq
  exact o _ eq

private theorem factor (m:Nat) (p:0<m):∃i z:Nat,z%2=1 ∧ m=2^i*z:=by
  induction m using Nat.strongRecOn with
  | ind m ih=>
    by_cases odd:m%2=1
    · exact ⟨0,m,odd,by simp⟩
    obtain ⟨i,v,ov,e⟩:=ih (m/2) (by omega) (by omega)
    exact ⟨1+i,v,ov,by rw [Nat.pow_add,Nat.mul_assoc,←e];omega⟩

theorem pick_exists (p:1≤u) : ∃i,Pick i u:=by
  obtain ⟨i,z,oz,f⟩:=factor (u+1).toNat (by omega)
  have g:((↑((2:Nat)^i*z)):Int)=2^i*(z:Int):=by simp
  exact ⟨i,z,by omega,by omega⟩

theorem mark_credit (q:Tight a n w u l d) (o:Other u) (m:u∈labels l) (pu:Pick i u) :
    (i:Int)≤balance n l d:=by
  obtain ⟨v,_,ev⟩:=pu
  exact q.credit.2 m o.three i ⟨v,ev⟩

#print axioms nonzero
#print axioms pick_exists

end WordBits.ByCase
