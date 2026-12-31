import BhMatch

namespace LP
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {n d:Nat} {x:Int} {c:Cell}

def FitsSigned (x:Int) (n d:Nat) :=
  ∀v:Int,-(2^(n-1))≤v→v<2^(n-1)→-(2^(d-1))≤v*x ∧ v*x<2^(d-1)

theorem signed_width (u:Good 11 x) (a:1≤n) (b:1≤d) :
    FitsSigned x n d ↔ n+span x≤d:=by
  have nx:=u.1
  have upper:x≤2^span x:=by
    by_cases root:x=1
    · subst x;decide
    exact Int.le_of_lt (u.range (by omega)).2.1
  have pm:=pos (n-1)
  constructor
  · intro ok
    have bound:=(ok (-(2^(n-1))) (Int.le_refl _) (by omega)).1
    rw [Int.neg_mul] at bound
    apply Nat.le_of_not_gt
    intro h
    by_cases root:x=1
    · subst x;rw [span_one] at h
      have low:=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide)
        (show d-1<n-1 by omega)
      rw [Int.mul_one] at bound
      omega
    obtain ⟨lo,_,two,_⟩:=u.range (by omega)
    have step:=Int.mul_lt_mul_of_pos_left lo pm
    rw [←Int.pow_add] at step
    have:=up (show d-1≤n-1+(span x-1) by omega)
    omega
  intro h v l r
  have hl:=Int.mul_le_mul_of_nonneg_right l (show 0≤x by omega)
  rw [Int.neg_mul] at hl
  have hr:=Int.mul_lt_mul_of_pos_right r (show 0<x by omega)
  have add:=Int.mul_le_mul_of_nonneg_left upper (Int.le_of_lt pm)
  rw [←Int.pow_add] at add
  have:=up (show n-1+span x≤d-1 by omega)
  omega

/-- Actual AdderGraphs-style signed charge, with exact widths. -/
def signedCharge (n:Nat) (c:Cell) : Int :=
  (n:Int)+offset c+(if c.op=.plus then 2*(c.r:Int) else (c.r:Int))

theorem signed_offset (s:Clean c) (n:Nat) : cutless 11 n c=(n:Int)+offset c:=by
  have left:=s.left.exact (Nat.le_refl _) (by decide)
  have right:=s.right.exact (Nat.le_refl _) (by decide)
  have out:=s.out.exact (Nat.le_refl _) (by decide)
  rw [cutless,offset,normalCarry,carry,left,right,out]
  split <;> split <;> omega

theorem signed_minimum (h:8≤n) : Sharp n (signedCharge n):=by
  apply full_charge _ (by omega)
  · intro c s
    have base:=cutless_le s (n:=11) (by decide) n
    rw [signed_offset s] at base
    rw [signedCharge];split <;>omega
  intro c _
  rw [signedCharge];split <;>constructor <;>first | omega | intro;omega

/-- The local exact-arithmetic jMCM expression, before any further
    inactive-row or big-M restrictions on whole programs. -/
def jCharge (n:Nat) (c:Cell) : Int :=
  (msb n c.z:Int)+c.r-min (msb n c.z) (normalGain c)-carry n c

theorem j_minimum (h:8≤n) : Sharp n (jCharge n):=by
  apply full_charge _ (by omega)
  · intro c s
    have base:=cutless_le s h n
    rw [cutless] at base
    rw [jCharge];omega
  intro c m
  have eq:=m.cutless_eq h n
  have g:=(m.gap h).2
  rw [cutless] at eq
  rw [jCharge];constructor <;> first | omega | intro; omega

def position (n:Nat) (x:Int) := msb n x-1

/-- Maximum permissible shift gain under C4.24--27, at given zero-based
    positions j for the unshifted parent and k for the output. -/
def maxGain (c:Cell) (j k:Nat) :=
  if c.op=.minusR then 0 else
    if c.p≤j ∨ c.op=.minusL then min k c.p else k

/-- Minimum-position active-gate price including output right shift. -/
def activeCharge (n:Nat) (c:Cell) : Int :=
  (position n c.z:Int)+1+c.r-maxGain c (position n c.y) (position n c.z)-carry n c

theorem gain_limit (h:8≤n) (s:Clean c) (k:¬(c.op=.plus ∧ msb n c.y≤c.p)) :
    maxGain c (position n c.y) (position n c.z)=min (position n c.z) (normalGain c):=by
  have y:=scaled s.right h
  cases op:c.op
  · have jump:¬msb n c.y≤c.p:=fun a=>k ⟨op,a⟩
    have e:c.p≤position n c.y:=by rw [position];omega
    simp [maxGain,normalGain,op,e]
  · simp [maxGain,normalGain,op]
  simp [maxGain,normalGain,op]

theorem active_lb (h:8≤n) (c:Cell) (s:Clean c) :
    appendix n c≤activeCharge n c:=by
  have z:=scaled s.out h
  rw [appendix,activeCharge]
  split
  · next d=>
    have free:=disjoint_price s h d.1 d.2
    have jump:¬ c.p≤position n c.y:=by
      rw [position]; have:=scaled s.right h;omega
    rw [free.2.1,maxGain,d.1]
    simp only [jump,reduceCtorEq,or_self,ite_false]
    omega
  next k=>
    rw [gain_limit h s k,position,cutless]
    omega

theorem active_match (h:8≤n) : Matches n (activeCharge n):=by
  intro c m
  obtain ⟨p,t⟩:=m.gap h
  have y:c.p≤position n c.y:=by rw [position];omega
  have z:normalGain c≤position n c.z:=by rw [position];omega
  have eq:maxGain c (position n c.y) (position n c.z)=normalGain c:=by
    cases op:c.op <;>simp [maxGain,normalGain,op,y] at z ⊢ <;>omega
  have w:=m.cutless_eq h n
  rw [cutless] at w
  rw [activeCharge,eq,position]
  exact ⟨by omega,fun _=>by omega⟩

theorem active_minimum (h:8≤n) : Sharp n (activeCharge n):=by
  have low:=appendix_policy (f:=appendix n) h ⟨fun _=>Int.le_refl _,fun _ _=>rfl⟩
  exact sharp_cost (low.increase (active_lb h)) (by unfold base_fee;split <;>omega)
    (active_match h).fixed

#print axioms signed_width
#print axioms signed_minimum
#print axioms j_minimum
#print axioms active_minimum
end LP
