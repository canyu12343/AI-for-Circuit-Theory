import BxOneCredit
namespace WordBits.One
set_option maxHeartbeats 1850000
variable {a b i j k n p r w:Nat} {x y u z:Int} {l:Net} {c:Cell}

/-- If an odd shifted coefficient equals a difference of two Mersenne
    values it is itself Mersenne, indexed by the difference of indices. -/
theorem diff_index (ox:x%2=1) (px:1≤x) (eq:2^p*x=M j-M k) :
    ∃i:Nat,1≤i ∧ x=M i ∧ j=k+i:=by
  have p0:=Int.mul_pos (pos p) (show 0<x by omega)
  have lt:k<j:=by
    by_cases h:j≤k
    · have:=up h
      unfold M at eq;omega
    omega
  obtain ⟨i,ei⟩:=Nat.exists_eq_add_of_le (show k≤j by omega)
  have e:M j-M k=2^k*M i:=by rw [ei,M,M,M,Int.pow_add,Int.mul_sub,Int.mul_one];omega
  exact ⟨i,by omega,(odd_cancel ox (odd (by omega)) (eq.trans e)).2,ei⟩

theorem sum_root (ox:x%2=1) (eq:2^p*x=1+M j) : x=1:=by
  have f:2^p*x=2^j*(1:Int):=by unfold M at eq;omega
  exact (odd_cancel ox (by decide) f).2

def Rule (i j k:Nat):Prop:=i=j ∧ i=k ∨ j=i+k ∨ k=i+j ∨ (i=1 ∧ (j=1 ∨ k=1))

theorem rule (hi:1≤i) (hj:1≤j) (hk:1≤k) (hp:1≤p)
    (e:Relation p (M i) (M j) (M k)) : Rule i j k:=by
  have px:1≤M i:=by have:=up hi;unfold M;omega
  unfold Rule
  rcases e with e|e|e
  · by_cases ee:j=1
    · have:=M_eq1 (sum_root (odd hi) (show 2^p*M i=1+M k by rw [ee] at e;exact e))
      omega
    by_cases ff:k=1
    · have:=M_eq1 (sum_root (odd hi) (show 2^p*M i=1+M j by rw [ff,Int.add_comm] at e;exact e))
      omega
    exact .inl (sum_eq (by omega) (by omega) hp e)
  · obtain ⟨b,_,eq,f⟩:=diff_index (odd hi) px e
    have:=M_inj eq;omega
  obtain ⟨b,_,eq,f⟩:=diff_index (odd hi) px e
  have:=M_inj eq;omega

theorem gate_rule (ok:c.ok) (hi:1≤i) (hj:1≤j) (hk:1≤k)
    (x:c.x=M i) (y:c.y=M j) (z:c.z=M k) : Rule i j k ∨ Rule k i j:=by
  have eq:=ok.2.2.2
  rw [x,y,z] at eq
  rcases ok.1 with ⟨hp,r⟩|⟨p,hr⟩
  · rw [r,Int.pow_zero,Int.one_mul] at eq
    left
    apply rule hi hj hk hp
    cases op:c.op <;> rw [op,Op.apply] at eq <;> unfold Relation <;> omega
  rw [p,Int.pow_zero,Int.one_mul] at eq
  right
  apply rule hk hi hj hr
  cases op:c.op <;> rw [op,Op.apply] at eq <;> unfold Relation <;> omega

theorem at4 (hi:2≤i) : (2:Int)^i%4=0:=by
  obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le hi
  rw [Int.pow_add];omega

theorem Trace.mod4 (t:Trace x 2) : x%4=3:=by
  obtain ⟨z,e⟩:=t;omega

theorem PlusAux.mod4 (h:PlusAux u) : u%4=1:=by
  obtain ⟨i,hi,rfl⟩:=h
  have:=at4 hi;omega

theorem PlusAux.noM (h:PlusAux u) (hi:2≤i) : u≠M i:=by
  have:=h.mod4;have:=at4 hi;unfold M;omega

theorem plus_gain (h:Clean a n w u (c::l)) (pl:PlusAux u) (hi:InBand a i) (out:c.z=M i) :
    gain n c≤1:=by
  obtain ⟨g,hx,hy,_⟩:=h.step
  by_cases high:2≤gain n c
  · have hi2:2≤i:=by have:=hi.1;have:=h.high;omega
    have t:Trace c.z 2:=by rw [out];exact (Trace.full i).drop hi2
    have ty:=(t.pass g (by decide) high).mod4
    have u4:=pl.mod4
    obtain ey|⟨j,hj,ej⟩:=h.tail.node hy (by omega)
    · omega
    have forcedM:∃b:Nat,1≤b ∧ c.x=M b ∧ (i=j+b ∨ j=i+b):=by
      have gp:=g.gain_le
      have r:c.r=0:=by rcases g.ok.1 with s|s <;> omega
      have eq:=g.ok.2.2.2
      rw [r,Int.pow_zero,Int.one_mul,out,ej] at eq
      cases s:c.op with
      | minusR=>simp [gain,s] at high
      | plus=>
        rw [s,Op.apply] at eq
        obtain ⟨b,p,x,e⟩:=diff_index g.left.2.1 g.left.1 (show 2^c.p*c.x=M i-M j by omega)
        exact ⟨b,p,x,.inl e⟩
      | minusL=>
        rw [s,Op.apply] at eq
        obtain ⟨b,p,x,e⟩:=diff_index g.left.2.1 g.left.1 (show 2^c.p*c.x=M j-M i by omega)
        exact ⟨b,p,x,.inr e⟩
    obtain ⟨b,p,x,e⟩:=forcedM
    unfold InBand at hi hj
    have bu:=pl.noM (i:=b) (by omega)
    rcases h.tail.node hx (by omega) with ex|⟨k,hk,ek⟩
    · have:=M_eq1 (x.symm.trans ex);omega
    have:=M_inj (x.symm.trans ek)
    have:=hk.1;omega
  omega

theorem plus_price (h:Clean a n w u (c::l)) (pl:PlusAux u)
    (hi:InBand a i) (out:c.z=M i) : (i:Int)-1≤delta n c:=by
  have pg:=plus_gain h pl hi out
  have g:=h.step.1
  have hi4:4≤i:=by have:=hi.1;have:=h.high;omega
  by_cases pos:0<gain n c
  · have par:¬OddAux c.y:=by
      by_cases ne:c.y≠u
      · exact pool_regular (h.tail.node h.step.2.2.1 ne)
      rintro ⟨b,bh,_,e⟩
      exact pl.noM (by omega) ((Classical.byContradiction ne).symm.trans e)
    have:=regular_price g hi4 hi.2.2 out pos par
    omega
  have:=g.low
  rw [out,span_M (by omega)] at this
  omega

#print axioms gate_rule
#print axioms plus_price

end WordBits.One
