import BiCross
import BiRead
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

/-- Every ordinary creation can pay against each valid logarithmic
    lower estimate. A disjoint addition consumes the optional low fee. -/
def Regular (b:Int) (a:Cell) (fee:Int) :=
  ∀j:Nat, (2:Int)^j≤a.z→ b+j-normalGain a-1≤fee

def Discount (b:Int) (a:Cell) (fee:Int) :=
  a.op=.plus ∧ b+span a.y≤(a.p:Int) ∧ 0≤fee

def OrdinaryRead (b:Int) (c:Cell) (fee:Int) :=
  if c.op=.minusL ∧ c.r=0 then b+span c.z-c.p≤fee
  else b+span c.z-1≤fee

structure Rates (b:Int) (f:Cell→Int) (l:Net):Prop where
  low:8≤b
  inPool:∀c∈l,c.x∈pool→c.y∈pool→c.z∈filter15→safe c=true→b+offset c≤f c
  high:∀a∈l,2048≤a.z→a.x∈pool→a.y∈pool→Regular b a (f a) ∨ Discount b a (f a)
  use:∀a∈l,2048≤a.z→∀c∈l,Read a c→OrdinaryRead b c (f c)

/-- Debit-producing read. Nonpositive debits can be ignored. -/
structure Debit (a c:Cell):Prop where
  z:c.z∈filter15
  x:c.x∈pool
  ny:c.z≠a.y
  eq:a.z=2^c.p*c.x+c.z
  big:slack c.z<c.p

theorem Debit.paid (g:Debit a c) : (2:Int)^c.p≤a.z:=by
  have xt:=(small g.x).1
  have zt:=(small (target g.z)).1
  have:=Int.mul_le_mul_of_nonneg_left xt (Int.le_of_lt (pos c.p))
  have:=g.eq
  omega

theorem Debit.ordinary {fee:Int} (g:Debit a c) (u:Up a)
    (r:Regular b a fee) : b+c.p-10≤fee:=by
  have tx:=r c.p g.paid
  rcases u.cases with ⟨op,e⟩|⟨op,_⟩
  · have eq:=e.symm.trans g.eq
    have vv:=v_pair eq
    have bound:=(gap u.y (target g.z) (Ne.symm g.ny)).1
    have ax:=(small u.x).1
    have ay:=(small u.y).1
    have add:=Int.mul_le_mul_of_nonneg_left ax (Int.le_of_lt (pos a.p))
    have py:=r a.p (by omega)
    simp [normalGain,op] at tx py
    omega
  simp [normalGain,op] at tx
  omega

theorem Up.base {fee:Int} (u:Up a) (high:2048≤a.z)
    (r:Regular b a fee) : b-1≤fee:=by
  rcases u.cases with ⟨op,e⟩|⟨op,_⟩
  · have ax:=(small u.x).1
    have ay:=(small u.y).1
    have add:=Int.mul_le_mul_of_nonneg_left ax (Int.le_of_lt (pos a.p))
    have py:=r a.p (by omega)
    simp [normalGain,op] at py
    omega
  have tx:=r 0 (by omega)
  simp [normalGain,op] at tx
  omega

theorem Discount.form {fee:Int} (r:Discount b a fee) (u:Up a) :
    a.z=2^a.p*a.x+a.y:=by
  rcases u.cases with ⟨_,e⟩|⟨op,_⟩
  · exact e
  have:=r.1;grind

theorem Debit.discount {fee:Int} (g:Debit a c) (u:Up a)
    (r:Discount b a fee) (lo:8≤b) :
    c.p=v (a.y-c.z) ∧ (a.y=5 ∨ a.y=7) ∧ b≤9:=by
  exact discount_row lo r.2.1 u.x u.y g.z g.x (Ne.symm g.ny)
    ((r.form u).symm.trans g.eq) g.big

theorem Debit.cover {t:Cell} (g:Debit a c) (w:Debit a t) (le:c.p≤t.p) :
    (c.p:Int)-slack c.z≤loss t.z t.p c.z:=by
  rw [loss]
  split
  · omega
  next ne=>
    have vv:=v_pair (w.eq.symm.trans g.eq)
    have bound:=(gap (target w.z) (target g.z) (Ne.symm ne)).1
    omega

theorem Debit.from_parent {fee:Int} (g:Debit a c) (u:Up a)
    (r:Discount b a fee) (lo:8≤b) :
    (c.p:Int)-slack c.z≤loss a.y 0 c.z:=by
  rw [loss,ite_eq_right g.ny]
  have:=(g.discount u r lo).1
  omega

end LP.Wide
