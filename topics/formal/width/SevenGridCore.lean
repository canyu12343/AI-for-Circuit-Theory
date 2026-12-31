import SevenGridData
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

variable {v:Aff} {X t b n:Int}

/-- These filters test necessary inequalities over X ≥ 2. The direction
    used for coverage never rejects a possible instance. -/
theorem lt_ok (large:2≤X) (h:v.eval X<n*X) : ltBound v n := by
  apply decide_eq_true
  by_cases lt:v.slope<n
  · exact .inl lt
  have e := Int.mul_le_mul_of_nonneg_left large (show 0≤v.slope-n by omega)
  rw [Int.sub_mul,Int.sub_mul] at e
  unfold Aff.eval at *
  rw [Int.mul_comm 2 n]
  right
  omega

theorem gt_ok (large:2≤X) (h:n*X<v.eval X) : gtBound v n := by
  apply decide_eq_true
  by_cases gt:n<v.slope
  · exact .inl gt
  have e := Int.mul_le_mul_of_nonneg_left large (show 0≤n-v.slope by omega)
  rw [Int.sub_mul,Int.sub_mul] at e
  unfold Aff.eval at *
  rw [Int.mul_comm 2 n]
  right
  omega

theorem unsigned_ok (large:2≤X) (bounds: -32<v.bias ∧ v.bias<32) (unit:16∣v.slope) :
    Signed (v.eval X) ((unsigned v).eval X) ∧ 0≤(unsigned v).eval X := by
  obtain ⟨a,ha⟩:=unit
  have nn:=Int.mul_le_mul_of_nonneg_right large (show (0:Int)≤16 by omega)
  unfold unsigned
  split
  · rename_i neg
    refine ⟨.inr ?_,?_⟩
    · simp [Aff.eval,Int.neg_mul];omega
    have sl:v.slope≤0:=by unfold Aff.eval at neg;omega
    have le:=Int.mul_le_mul_of_nonpos_left sl large
    simp only [Aff.eval,Int.neg_mul] at *
    omega
  rename_i nonneg
  have sl:0≤v.slope:=by unfold Aff.eval at nonneg;omega
  have le:=Int.mul_le_mul_of_nonneg_left large sl
  refine ⟨.inl rfl,?_⟩
  unfold Aff.eval at *
  omega

theorem multiple {n:Nat} (e:n≤4) (a:Int) : 16∣2^(8-n)*a := by
  refine ⟨2^(4-n)*a,?_⟩
  rw [←Int.mul_assoc,show (16:Int)*2^(4-n)=2^(8-n) from pow_prod (m:=4) (by omega)]

theorem unsigned_eq (large:2≤X) (bounds: -32<v.bias ∧ v.bias<32) (unit:16∣v.slope)
    (sg:Signed (v.eval X) y) (py:0<y) : (unsigned v).eval X=y := by
  obtain ⟨sg',p⟩:=unsigned_ok large bounds unit
  unfold Signed at *
  omega

theorem shifted_odd_aff {x:Int} (ox:IsOdd x) (large:1≤w) (A:Int) :
    IsOdd (A*2^w+x) := by
  obtain ⟨m,e⟩:=Nat.exists_eq_add_of_le large
  rw [show w=m+1 by omega,Int.mul_comm,Int.add_comm]
  exact ox.add_even _ _

theorem carve_ok {n:Nat} (large:1≤w) (og:IsOdd g)
    (v:-(2^(n+1))<b ∧ b<2^(n+1)) :
    IsOdd ((carve n g b).eval (2^w)) ∧
    ∃k:Nat, 2^n*g*2^w+b=2^k*(carve n g b).eval (2^w) := by
  induction n generalizing b with
  | zero =>
    rw [carve]
    split
    · rename_i eq
      subst b
      refine ⟨by simpa [Aff.eval] using og,w,?_⟩
      simp [Aff.eval,Int.mul_comm]
    rename_i ne
    have ob:IsOdd b:=⟨b/2,by omega⟩
    exact ⟨shifted_odd_aff ob large g,0,by simp [Aff.eval]⟩
  | succ n ih =>
    rw [carve]
    split
    · rename_i odd
      have ob:IsOdd b:=⟨b/2,by omega⟩
      exact ⟨shifted_odd_aff ob large _,0,by simp [Aff.eval]⟩
    rename_i even
    rw [Int.pow_succ] at v
    obtain ⟨ok,k,eq⟩:=ih (b:=b/2) (by omega)
    refine ⟨ok,k+1,?_⟩
    rw [Int.pow_succ,Int.pow_succ,Int.mul_comm (2^k) 2,Int.mul_assoc 2 (2^k),←eq]
    have l:2^n*2*g*2^w=2*(2^n*g*2^w):=by grind
    omega

theorem iso {n k:Nat} (oa:IsOdd a) (ob:IsOdd b) (pb:0<b)
    (eq:2^n*a=2^k*b) : a=b := Isame oa ob pb eq

#print axioms carve_ok
end Safe.Seven.Mesh
