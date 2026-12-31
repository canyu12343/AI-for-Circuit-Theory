import BxScale
namespace WordBits
set_option maxHeartbeats 1600000
variable {c:Cell} {n w:Nat}
namespace Proper
variable (g:Proper n w c)
include g

theorem balance : delta n c=(span c.z:Int)-gain n c-carry n c:=by
  unfold delta units baseCost
  rw [g.out.exact g.hn g.two]
  omega

theorem low : (span c.z:Int)-gain n c-1≤delta n c:=by
  rw [g.balance]
  unfold carry
  split <;> omega

theorem gain_le : gain n c≤c.p:=gain_bound g.two g.hn g.p g.right.1

theorem gain_plus (h:c.op=.plus) : gain n c=c.p:=by
  have t:=(g.right.exact g.hn g.two)
  have :=g.hn
  have :=g.p
  rw [gain,h,ite_eq_left (by omega)]

theorem pass (p:0<gain n c) : ∃t:Int,c.z=c.y+2^(gain n c)*t:=by
  have h:=g.gain_le
  have cr:c.r=0:=by rcases g.ok.1 with u|u <;> omega
  have eq:=g.ok.2.2.2
  rw [cr,Int.pow_zero,Int.one_mul] at eq
  cases s:c.op with
  | plus=>
    rw [s,Op.apply] at eq
    exact ⟨c.x,by rw [g.gain_plus s];omega⟩
  | minusR=>simp [gain,s] at p
  | minusL=>
    rw [s,Op.apply] at eq
    have hgp:gain n c=c.p:=by rw [gain,s]
    exact ⟨-c.x,by rw [hgp,Int.mul_neg];omega⟩

theorem negative (hi:1<c.z) (neg:delta n c<0) :
    c.op=.minusL ∧ c.r=0 ∧ span c.z<c.p ∧ c.y=2^c.p*c.x+c.z ∧ delta n c=(span c.z:Int)-c.p := by
  obtain ⟨_,hz,sz,_⟩:=g.out.range hi
  have ge:=g.low
  have val:=g.gain_le
  have r:c.r=0:=by rcases g.ok.1 with u|u <;> omega
  have eq:=g.ok.2.2.2
  rw [r,Int.pow_zero,Int.one_mul] at eq
  have px:=g.left.1
  have py:=g.right.1
  have t:=Int.mul_le_mul_of_nonneg_left px (Int.le_of_lt (pos c.p))
  cases s:c.op with
  | plus=>
    rw [s,Op.apply] at eq
    have:=up (show span c.z≤c.p by omega)
    omega
  | minusR=>
    have e:gain n c=0:=by rw [gain,s]
    omega
  | minusL=>
    rw [s,Op.apply] at eq
    have y:=monotone g.two g.out.1 (show c.z≤c.y by have:=pos c.p;omega)
    have cost:=g.balance
    have cc:carry n c=0:=by unfold carry;split <;> omega
    have gp:gain n c=c.p:=by rw [gain,s]
    exact ⟨rfl,r,by omega,by omega,by omega⟩
end Proper

#print axioms Proper.negative
#print axioms Proper.pass
end WordBits
