import BxOneDebt
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

/-- Exceptional auxiliary families. -/
def OddAux (u:Int):Prop:=∃b:Nat,3≤b ∧ b%2=1 ∧ u=M b
def PlusAux (u:Int):Prop:=∃b:Nat,2≤b ∧ u=2^b+1

theorem upper2 (g:Good w x) : x≤2^span x:=by
  by_cases e:x=1
  · rw [e,span_one];decide
  exact Int.le_of_lt (g.range (by have:=g.1;omega)).2.1

/-- For M_i an extra carry saving alongside a positive gain
    forces the unshifted parent to be M_(i-1). -/
theorem carry_case (g:Proper n w c) (hi:3≤i) (out:c.z=M i)
    (pg:0<gain n c) (cc:carry n c≠0) : c.y=M (i-1):=by
  have gp:=g.gain_le
  have r:c.r=0:=by rcases g.ok.1 with f|f <;> omega
  have f:=g.ok.2.2.2
  rw [r,out,Int.pow_zero,Int.one_mul] at f
  have hax:span c.x+c.p<i ∧ span c.y<i:=by
    have e:=g.out.exact g.hn g.two
    rw [out,span_M (by omega)] at e
    unfold carry at cc
    rw [g.left.exact g.hn g.two,g.right.exact g.hn g.two,out,e,r] at cc
    split at cc <;> omega
  have lx:=Int.mul_le_mul_of_nonneg_left (upper2 g.left) (Int.le_of_lt (pos c.p))
  rw [←Int.pow_add] at lx
  have lx':=up (show c.p+span c.x≤i-1 by omega)
  have ly:c.y<2^(i-1):=by
    by_cases e:c.y=1
    · have:=up (show 1≤i-1 by omega);omega
    have:=(g.right.range (by have:=g.right.1;omega)).2.1
    have:=up (show span c.y≤i-1 by omega)
    omega
  have e:(2:Int)^i=2^(i-1)*2:=by rw [←Int.pow_succ,show (i-1).succ=i by omega]
  have px:=Int.mul_pos (pos c.p) (show 0<c.x from g.left.1)
  cases s:c.op with
  | minusR=>simp [gain,s] at pg
  | minusL=>rw [s,Op.apply,M] at f;omega
  | plus=>rw [s,Op.apply,M] at f;unfold M;omega

theorem regular_price (g:Proper n w c) (hi:4≤i) (even:i%2=0) (out:c.z=M i)
    (pg:0<gain n c) (par:¬OddAux c.y) :
    (i:Int)-gain n c≤delta n c:=by
  have nc:carry n c=0:=by
    by_cases ne:carry n c≠0
    · exact (par ⟨i-1,by omega,by omega,carry_case g (by omega) out pg ne⟩).elim
    omega
  rw [g.balance,out,span_M (by omega),nc];omega

theorem pool_regular (e:InPool a y) : ¬OddAux y:=by
  rintro ⟨b,hb,ob,out⟩
  rcases e with e|⟨j,hj,e⟩
  · have:=M_eq1 (out.symm.trans e);omega
  have:=M_inj (out.symm.trans e)
  have:=hj.2.2;omega

theorem roots_case (g:Proper n w c) (big:1<c.z) (hx:c.x=1) (hy:c.y=1) :
    c.z=3 ∨ PlusAux c.z ∨ (2≤c.p ∧ c=direct c.p):=by
  have f:=g.ok.2.2.2
  rw [hx,hy,Int.mul_one] at f
  rcases g.ok.1 with ⟨p,r⟩|⟨p,r⟩
  · rw [r,Int.pow_zero,Int.one_mul] at f
    have:=pos c.p
    cases s:c.op with
    | minusL=>rw [s,Op.apply] at f;omega
    | plus=>
      rw [s,Op.apply] at f
      by_cases le:2≤c.p
      · exact .inr (.inl ⟨c.p,le,by omega⟩)
      have:=up (show c.p≤1 by omega)
      have:=up p
      exact .inl (by omega)
    | minusR=>
      rw [s,Op.apply] at f
      have hp:2≤c.p:=by
        by_cases le:c.p≤1
        · have:=up le;omega
        omega
      refine .inr (.inr ⟨hp,?_⟩)
      cases c
      simp only at hx hy r f s
      simp only [direct,hx,hy,r,f.symm,s,M]
  rw [p,Int.pow_zero] at f
  have:=Int.mul_le_mul_of_nonneg_right (up r) (Int.le_of_lt g.ok.2.1)
  cases s:c.op <;> rw [s,Op.apply] at f <;> omega

/-- With only labels 1 and 3 a large target must be direct. -/
theorem tiny_direct (g:Proper n w c) (hi:6≤i) (out:c.z=M i)
    (hx:c.x=1 ∨ c.x=3) (hy:c.y=1 ∨ c.y=3) : c=direct i:=by
  have f:=g.ok.2.2.2
  rw [out] at f
  have lo:=up hi
  have z:M i≥63:=by unfold M;omega
  have lb:=Int.mul_le_mul_of_nonneg_right (up (Nat.zero_le c.r)) (show 0≤M i by omega)
  have t:=Int.mul_le_mul_of_nonneg_left (show c.x≤3 by omega) (Int.le_of_lt (pos c.p))
  have posx:=Int.mul_pos (pos c.p) (show 0<c.x from g.left.1)
  have hp:4≤c.p:=by
    by_cases le:c.p≤3
    · have:=up le
      cases s:c.op <;> rw [s,Op.apply] at f <;> omega
    omega
  have r:c.r=0:=by rcases g.ok.1 with e|e <;> omega
  rw [r,Int.pow_zero,Int.one_mul] at f
  obtain ⟨q,eq⟩:=Nat.exists_eq_add_of_le hp
  obtain ⟨b,eb⟩:=Nat.exists_eq_add_of_le (show 4≤i by omega)
  have pf:(2:Int)^c.p*c.x=16*(2^q*c.x):=by rw [eq,Int.pow_add,Int.mul_assoc];rfl
  have pi:M i=16*2^b-1:=by rw [eb,M,Int.pow_add];rfl
  have op:c.op=.minusR:=by
    cases s:c.op <;> first | rfl | (rw [s,Op.apply] at f;omega)
  rw [op,Op.apply] at f
  have y:c.y=1:=by omega
  have fi:2^c.p*c.x=2^i*(1:Int):=by unfold M at f;omega
  obtain ⟨p,x⟩:=odd_cancel g.left.2.1 (by decide) fi
  cases c
  simp only at x y p r op out
  simp only [direct,x,y,p,r,op,out]

#print axioms carry_case
#print axioms roots_case
#print axioms tiny_direct

end WordBits.One
