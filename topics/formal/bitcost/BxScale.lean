import BxBase
namespace WordBits
set_option maxHeartbeats 1300000
variable {n w i:Nat} {x:Int}

theorem span_one : span 1=0:=by simp [span]
theorem span_M (hi:2≤i) : span (M i)=i:=by
  have b:=large hi
  have v:=up (show 1≤i-1 by omega)
  have h:(2:Int)^i=2^(i-1)*2:=by rw [←Int.pow_succ,show (i-1).succ=i by omega]
  have e:((2:Int)^i)=(↑((2:Nat)^i):Int):=by simp
  have f:((2:Int)^(i-1))=(↑((2:Nat)^(i-1)):Int):=by simp
  have q:2^(i-1)≤(M i).toNat ∧ (M i).toNat<2^(i-1+1):=by
    rw [show i-1+1=i by omega]
    unfold M;omega
  rw [span,ite_eq_right (by omega),(Nat.log2_eq_iff (by omega)).mpr q];omega

theorem Good.range (g:Good w x) (big:1<x) :
    2^(span x-1)<x ∧ x<2^(span x) ∧ 2≤span x ∧ span x≤w:=by
  have b0:=Nat.log2_self_le (show x.toNat≠0 by omega)
  have b1:=Nat.lt_log2_self (n:=x.toNat)
  have e0:(2:Int)^x.toNat.log2 = (↑((2:Nat)^x.toNat.log2):Int):=by simp
  have e1:(2:Int)^(x.toNat.log2+1) = (↑((2:Nat)^(x.toNat.log2+1)):Int):=by simp
  have s:span x=x.toNat.log2+1:=by rw [span,ite_eq_right (by omega)]
  have hi:x<2^span x :=by rw [s];omega
  have lo:2≤span x:=by
    by_cases z:span x≤1
    · have:=up z;omega
    omega
  have sw:span x≤w:=by
    by_cases z:w<span x
    · have:=up (show w≤x.toNat.log2 by omega)
      have:=g.2.2;omega
    omega
  have lt:2^(span x-1)<x:=by
    have eq:2^(span x-1)≤x:=by rw [s,show x.toNat.log2+1-1=x.toNat.log2 by omega];omega
    have e:(2:Int)^(span x-1)=2^(span x-2)*2:=by
      rw [←Int.pow_succ,show (span x-2).succ=span x-1 by omega]
    have:=g.2.1
    omega
  exact ⟨lt,hi,lo,sw⟩

theorem Good.exact (g:Good w x) (hn:w≤n) (two:2≤n) : msb n x=n+span x:=by
  by_cases e:x=1
  · rw [e,span_one,one two,Nat.add_zero]
  obtain ⟨lo,hi,lg,_⟩:=g.range (by have:=g.1;omega)
  have h:=up hn
  have ok:=g.2.2
  have p:=g.1
  apply exact_msb _ (by omega)
  have first:=Int.mul_le_mul_of_nonneg_left (show 2^(span x-1)+1≤x by omega)
    (Int.le_of_lt (pos n))
  rw [Int.mul_add,Int.mul_one,←Int.pow_add] at first
  have last:=Int.mul_lt_mul_of_pos_left hi (pos n)
  rw [←Int.pow_add] at last
  rw [Range,M,Int.sub_mul,Int.one_mul,show n+span x-1=n+(span x-1) by omega]
  omega

#print axioms Good.range
#print axioms Good.exact
end WordBits
