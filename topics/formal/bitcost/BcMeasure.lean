import BcBuild
/- On positive odd outputs and input magnitude 2^n-1 (n ≥ 2), the two
   MSB conventions ceil(log2(Xz)) and ceil(log2(Xz+1)) coincide.
   The strict intervals below check this independently of rounding. -/
namespace WordBits
set_option maxHeartbeats 1500000
variable {a i k n w:Nat} {x:Int}

def msb (n:Nat) (x:Int) : Nat := ((M n*x).toNat).log2+1
def Range (n:Nat) (x:Int) (k:Nat) := 2^(k-1)<M n*x ∧ M n*x<2^k

theorem exact_msb (r:Range n x k) (h:0<k) : msb n x=k := by
  obtain ⟨lo,hi⟩:=r
  obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le (show 1≤k by omega)
  rw [show k=j+1 by omega] at lo hi ⊢
  rw [show j+1-1=j by omega] at lo
  have p:=pos j
  have l:(2:Nat)^j≤(M n*x).toNat:=by
    have t:((2:Nat)^j:Int)=(2:Int)^j:=by simp
    omega
  have u:(M n*x).toNat<(2:Nat)^(j+1):=by
    have t:((2:Nat)^(j+1):Int)=(2:Int)^(j+1):=by simp
    omega
  unfold msb
  rw [(Nat.log2_eq_iff (show (M n*x).toNat≠0 by omega)).mpr ⟨l,u⟩]

theorem root_range (h:2≤n) : Range n 1 n := by
  have two:=up (show 1≤n-1 by omega)
  have e:(2:Int)^n=2^(n-1)*2:=by
    rw [←Int.pow_succ,show (n-1).succ=n by omega]
  unfold Range M
  omega

theorem prod_range (hn:2≤n) (hi:2≤i) : Range n (M i) (n+i) := by
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hn
  obtain ⟨s,hs⟩:=Nat.exists_eq_add_of_le hi
  have l:=pos r
  have t:=pos s
  have ea:M n=4*2^r-1:=by rw [M,hr,Int.pow_add];rfl
  have eb:M i=4*2^s-1:=by rw [M,hs,Int.pow_add];rfl
  have p:=Int.mul_pos l t
  have lr:=Int.mul_le_mul_of_nonneg_left (show 1≤(2:Int)^s by omega) (Int.le_of_lt l)
  have ls:=Int.mul_le_mul_of_nonneg_right (show 1≤(2:Int)^r by omega) (Int.le_of_lt t)
  have small:(2:Int)^(n+i-1)=8*(2^r*2^s):=by
    rw [show n+i-1=3+(r+s) by omega,Int.pow_add,Int.pow_add];rfl
  have big:(2:Int)^(n+i)=16*(2^r*2^s):=by
    rw [show n+i=4+(r+s) by omega,Int.pow_add,Int.pow_add];rfl
  have eq:M n*M i=16*(2^r*2^s)-4*2^r-4*2^s+1:=by rw [ea,eb];grind
  unfold Range
  omega

theorem one (h:2≤n) : msb n 1=n:=exact_msb (root_range h) (by omega)
theorem prod (h:2≤n) (b:2≤i) : msb n (M i)=n+i:=exact_msb (prod_range h b) (by omega)
theorem three (h:2≤n) : msb n 3=n+2:=prod (i:=2) h (by decide)

#print axioms root_range
#print axioms prod_range
#print axioms prod
end WordBits
