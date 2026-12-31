import BzRow25

/- Unbounded extension of the LP15 one-helper price theorem.
   The truncated valuation is exact on every nonzero signed pair
   difference used below. No stored-label or exponent cap is assumed. -/
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

abbrev pool := 1::filter15
variable {i j p k:Nat} {x y z e h d:Int}

def v (a:Int):Nat := (strip 12 a).1

theorem strip_lower (d:Int) (j k:Nat) :
    min j k≤(strip k (2^j*d)).1:=by
  induction j generalizing k with
  | zero=>simp
  | succ j ih=>
    cases k with
    | zero=>simp
    | succ k=>
      have a:(2:Int)^(j+1)*d=2*(2^j*d):=by rw [Int.pow_succ];grind
      have b:(2*(2^j*d))%2≠1:=by omega
      rw [a,strip,ite_eq_right b,Int.mul_ediv_cancel_left _ (by decide:(2:Int)≠0)]
      have:=ih k
      dsimp only
      omega

theorem v_lower (a:d=2^j*x) : min j 12≤v d:=by
  rw [a,v];exact strip_lower _ _ _

theorem v_exact (a:d=2^j*x) (od:x%2=1) (b:j≤12) : v d=j:=by
  rw [a,v,decompose od b]

theorem p_le (eq:2^j*x+y=2^k*d+e) (a:j≤k) : min j 12≤v (y-e):=by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le a
  apply v_lower (x:=2^i*d-x)
  rw [Int.mul_sub,←Int.mul_assoc,←Int.pow_add]
  omega

theorem v_pair (eq:2^j*x+y=2^k*d+e) : min (min j k) 12≤v (y-e):=by
  rcases Nat.le_total j k with a|a
  · rw [Nat.min_eq_left a];exact p_le eq a
  rw [Nat.min_eq_right a]
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le a
  apply v_lower (x:=d-2^i*x)
  rw [Int.mul_sub,←Int.mul_assoc,←Int.pow_add]
  omega

theorem v_strict (eq:2^j*x+y=2^k*d+e) (a:k<j) (b:k≤12)
    (odd:d%2=1) : v (y-e)=k:=by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show k+1≤j by omega)
  apply v_exact (x:=d-2^(1+i)*x) _ _ b
  · rw [Int.mul_sub,←Int.mul_assoc,←Int.pow_add]
    rw [Nat.add_assoc] at eq
    omega
  rw [Int.pow_add,Int.pow_one,Int.mul_assoc]
  omega

theorem small {x:Int} (a:x∈pool) : 1≤x ∧ x%2=1 ∧ x≤1197 ∧ span x≤11:=by
  have tab:∀u∈pool,1≤u ∧ u%2=1 ∧ u≤1197 ∧ span u≤11:=by decide +kernel
  exact tab _ a

theorem pair_check (a:y∈pool) (b:e∈pool) :
    (y≠e→v (y-e)≤9 ∧ v (y-e)≤span y+4) ∧
      v (y- -e)≤9 ∧ v (y- -e)≤span y+4:=by
  have tab:∀y∈pool,∀e∈pool,
      (y≠e→v (y-e)≤9 ∧ v (y-e)≤span y+4) ∧
        v (y- -e)≤9 ∧ v (y- -e)≤span y+4:=by decide +kernel
  exact tab _ a _ b

theorem gap (a:y∈pool) (b:e∈pool) (ne:y≠e) :
    v (y-e)≤9 ∧ v (y-e)≤span y+4:=(pair_check a b).1 ne

theorem target {z:Int} (a:z∈filter15) : z∈pool:=List.mem_cons_of_mem _ a

end LP.Wide
