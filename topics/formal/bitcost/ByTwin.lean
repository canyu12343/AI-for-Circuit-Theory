import ByPathPack
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {P Q:Nat→Prop} {B C:Int}

/-- A uniform two-point exceptional set for a family of exponents. -/
def Twin (P:Nat→Prop) : Prop := ∃j k,∀i,P i→i=j ∨ i=k
def Thin (P:Nat→Prop) : Prop := ∀i j,P i→P j→i=j

theorem Thin.spot (h:Thin P) : ∃j,∀i,P i→i=j:=by
  by_cases yes:∃i,P i
  · obtain ⟨j,e⟩:=yes;exact ⟨j,fun i m=>h i j m e⟩
  exact ⟨0,fun i m=>(yes ⟨i,m⟩).elim⟩

theorem two_spots (h:Thin P) (g:Thin Q) : Twin (fun i=>P i ∨ Q i):=by
  obtain ⟨p,x⟩:=h.spot
  obtain ⟨q,y⟩:=g.spot
  exact ⟨p,q,fun i t=>t.imp (x i) (y i)⟩

theorem Twin.subset (h:Twin P) (sub:∀i,Q i→P i) : Twin Q:=by
  obtain ⟨j,k,f⟩:=h
  exact ⟨j,k,fun i m=>f i (sub i m)⟩

theorem Twin.pull (h:Twin P) (small:∀i,Q i→p<i) (sub:∀i,Q i→P (i-p)) :
    Twin Q:=by
  obtain ⟨j,k,f⟩:=h
  refine ⟨p+j,p+k,?_⟩
  intro i m
  have:=small i m;have:=f _ (sub i m)
  omega

theorem fixed (p:Nat) (B:Int) : Thin (fun i=>p<i ∧ 2^(i-p)=B):=by
  rintro i j ⟨a,h⟩ ⟨b,g⟩
  have:=inj (h.trans g.symm)
  omega

theorem big_power (h:(2:Int)^i<(2:Int)^j) : i<j:=by
  by_cases bad:j≤i
  · have:=up bad;omega
  omega

theorem sum_window (eq:2^i+2^j=B) :
    (2:Int)^max i j<B ∧ B≤2^(max i j + 1):=by
  have:=pos i;have:=pos j
  rw [Int.pow_succ]
  by_cases e:i≤j
  · rw [Nat.max_eq_right e];have:=up e;omega
  have e':j≤i:=by omega
  rw [Nat.max_eq_left e'];have:=up e';omega

theorem pair_exponents (eq:2^i+2^j=B) (same:2^p+2^q=B) :
    i=p ∨ i=q:=by
  obtain ⟨lo,hi⟩:=sum_window eq
  obtain ⟨lo',hi'⟩:=sum_window same
  have:=big_power (Int.lt_of_lt_of_le lo hi')
  have:=big_power (Int.lt_of_lt_of_le lo' hi)
  have val:max i j=max p q:=by omega
  by_cases e:i=max p q
  · omega
  have jh:j=max p q:=by omega
  rcases (show j=p ∨ j=q by omega) with rfl|rfl
  · exact .inr (inj (by omega))
  exact .inl (inj (by omega))

theorem sum_cases (B:Int) :
    Twin (fun i=>2^i=B ∨ ∃j,2^i+2^j=B):=by
  by_cases pw:∃h,2^h=B
  · obtain ⟨h,e⟩:=pw
    refine ⟨h,h-1,?_⟩
    rintro i (same|⟨j,eq⟩)
    · exact .inl (inj (same.trans e.symm))
    obtain ⟨lo,hi⟩:=sum_window eq
    rw [←e] at lo hi
    have:=big_power lo
    have u:h≤max i j+1:=by
      by_cases bad:max i j+1<h
      · have:=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) bad
        omega
      omega
    have hh:h=h-1+1:=by omega
    have f:2^(h-1)+2^(h-1)=B:=by
      have t:(2:Int)^(h-1+1)=2^(h-1)*2:=Int.pow_succ _ _
      rw [hh.symm] at t;omega
    exact .inr ((pair_exponents eq f).elim id id)
  by_cases some:∃p q:Nat,2^p+2^q=B
  · obtain ⟨p,q,s⟩:=some
    exact ⟨p,q,fun i m=>by
      rcases m with e|⟨j,f⟩
      · exact (pw ⟨i,e⟩).elim
      exact pair_exponents f s⟩
  exact ⟨0,0,fun i m=>(m.elim (fun e=>pw ⟨i,e⟩)
    (fun ⟨j,e⟩=>some ⟨i,j,e⟩)).elim⟩

theorem diff_window (posB:0<B) (r:2^i=B ∨ ∃j,2^i=B+2^j) :
    B≤2^i ∧ (2:Int)^i≤B*2:=by
  rcases r with e|⟨j,e⟩
  · omega
  have p:=pos j
  have h:=big_power (i:=j) (j:=i) (by omega)
  have u:=up (show j+1≤i by omega)
  rw [Int.pow_succ] at u;omega

theorem diff_cases (p:Nat) (posB:0<B) :
    Thin (fun i=>p<i ∧ i%2=0 ∧ (2^(i-p)=B ∨ ∃j,2^(i-p)=B+2^j)):=by
  rintro i j ⟨a,o,e⟩ ⟨b,r,g⟩
  obtain ⟨lo,hi⟩:=diff_window posB e
  obtain ⟨lo',hi'⟩:=diff_window posB g
  have one:i-p≤j-p+1:=by
    by_cases bad:j-p+1<i-p
    · have:=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) bad
      rw [Int.pow_succ] at this;omega
    omega
  by_cases bad:i-p+1<j-p
  · have:=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) bad
    rw [Int.pow_succ] at this;omega
  omega

#print axioms sum_cases
#print axioms diff_cases
end WordBits.Frontier
