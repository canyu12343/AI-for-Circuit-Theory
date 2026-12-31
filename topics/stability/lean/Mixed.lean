import AdditiveCover
/- Recovery of the two target exponents from a single mixed auxiliary. -/
namespace Gap

def Exp (r : Nat) : Prop := ∃ i : Nat, r = 2^i

theorem less_pow_of_less {p q : Nat} (lt : p < q) : (2:Int)^p < 2^q :=
  Int.pow_lt_pow_of_lt (by decide) lt

theorem less_of_less_pow {p q : Nat} (h : (2:Int)^p < 2^q) : p < q := by
  have hn : ¬q<p := fun lt => by have := less_pow_of_less lt; omega
  have ne : p≠q := fun e => by rw [e] at h; omega
  omega

theorem exp_low {r s : Nat} (hr : Exp r) (hs : Exp s) (lt : r<s) :
    (2:Nat)^(ν ((s-r:Nat):Int)) = r := by
  obtain ⟨i,rfl⟩ := hr
  obtain ⟨j,rfl⟩ := hs
  have hij := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  rw [Int.natCast_sub (by omega),Int.natCast_pow,Int.natCast_pow]
  change (2:Nat)^ν ((2:Int)^j - 2^i) = 2^i
  rw [(fact_pos_minus hij).1]

theorem add_half_odd {M : Int} {r s : Nat} (even : ∃ x, M=2*x)
    (hr : 2 ≤ r) (hs : 2 ≤ s) : ∃ u, IsOdd u ∧ target M r + target M s=2*u := by
  obtain ⟨m,rfl⟩ := even
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show 1<r by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt (show 1<s by omega)
  have h₁ : r=d+1+1 := by omega
  have h₂ : s=e+1+1 := by omega
  refine ⟨2*(m-2^d-2^e)+1,⟨_,rfl⟩,?_⟩
  unfold target
  rw [h₁,h₂,Int.pow_succ,Int.pow_succ,Int.pow_succ,Int.pow_succ]
  grind

noncomputable def mixedLabels (M a : Int) : List Nat :=
  let C := M+1-a
  let v := ν C
  let d := ν (a+1)
  let low := (2:Nat)^ν d
  [v+1, v+1+ν (core C-1), low, low+d, v, v+ν (core C+1)-1]

theorem mixed_sum {M a : Int} {r s : Nat} (lt : r<s)
    (e : 2*a=target M r + target M s) :
    r ∈ mixedLabels M a ∧ s ∈ mixedLabels M a := by
  let C := M+1-a
  have eq : 2*C=2^r+2^s := by unfold C; unfold target at e; omega
  have hc : 0<C := by have := Int.pow_pos (m:=r) (n:=2) (by decide); have := Int.pow_pos (m:=s) (n:=2) (by decide); omega
  have hr := (fact_pos_plus lt).1
  rw [← eq,show 2*C=2^1*C by simp, fact_shift hc 1] at hr
  obtain ⟨ho,hf⟩ := odd_eq hc
  have hcf := (fact (by omega : 0<2*C) ho (p:=1+ν C)
      (by rw [Int.pow_add,Int.pow_one,Int.mul_assoc,← hf])).2
  have hs := (fact_pos_plus lt).2
  rw [← eq,hcf] at hs
  have k : ν (core C-1) = s-r := by rw [hs,show 1+(2:Int)^(s-r)-1=2^(s-r) by omega,(fact_pow _).1]
  change (1+ν (M+1-a)=r) at hr
  change (ν (core (M+1-a)-1)=s-r) at k
  simp [mixedLabels]
  omega

theorem mixed_diff {M a : Int} {r s q : Nat} (lt : r<s) (hr : Exp r) (hs : Exp s)
    (ho : IsOdd a) (e : 2^q*a=target M r - target M s) :
    r ∈ mixedLabels M a ∧ s ∈ mixedLabels M a := by
  have pos := less_pow_of_less lt
  have eq : 2^s - 2^r = (2:Int)^q*a := by unfold target at e; omega
  have h := (fact (by omega) ho eq).2
  rw [(fact_pos_minus lt).2] at h
  have d : ν (a+1) = s-r := by rw [← h,show (2:Int)^(s-r)-1+1=2^(s-r) by omega,(fact_pow _).1]
  simp [mixedLabels,d,exp_low hr hs lt]
  omega

theorem mixed_big {M a : Int} {r s : Nat} (ha : Good M a)
    (e : 2*target M r=target M s+a) :
    r ∈ mixedLabels M a ∧ s ∈ mixedLabels M a := by
  have eq : 2^(r+1)-2^s=M+1-a := by unfold target at e; rw [Int.pow_succ]; omega
  have lt := less_of_less_pow (show (2:Int)^s<2^(r+1) by unfold Good at ha;omega)
  have he := fact_pos_minus lt
  rw [eq] at he
  have k : ν (core (M+1-a)+1)=r+1-s := by
    rw [he.2,show (2:Int)^(r+1-s)-1+1=2^(r+1-s) by omega,(fact_pow _).1]
  simp [mixedLabels]
  omega

theorem mixed_sc_ordered {M a : Int} {r s : Nat} (even : ∃ x, M=2*x)
    (ha : Good M a) (low : 2≤r) (lt : r<s) (hr : Exp r) (hs : Exp s)
    (sc : Sc a (target M r) (target M s)) :
    r ∈ mixedLabels M a ∧ s ∈ mixedLabels M a := by
  obtain ⟨q,hq,e⟩ := sc
  rcases e with e|e|e
  · obtain ⟨u,ho,hu⟩ := add_half_odd even low (by omega : 2≤s)
    have pos := Int.mul_pos (Int.pow_pos (by decide : (0:Int)<2) (m:=q)) ha.1
    have hu' : ν (2^q*a) = 1 := (fact pos ho (p:=1) (by rw [Int.pow_one,e,hu])).1
    have eq : q=1 := (fact pos ha.2.2 rfl).1.symm.trans hu'
    rw [eq,Int.pow_one] at e
    exact mixed_sum lt e
  · exact mixed_diff lt hr hs ha.2.2 e
  · have pos := Int.mul_pos (Int.pow_pos (by decide : (0:Int)<2) (m:=q)) ha.1
    have t := less_pow_of_less lt
    unfold target at e
    omega

theorem mixed_gate {M a : Int} {r s : Nat} (even : ∃ x, M=2*x)
    (ha : Good M a) (lowr : 2≤r) (lows : 2≤s) (ne : r≠s) (hr : Exp r) (hs : Exp s)
    (br : Big M (target M r)) (bs : Big M (target M s))
    (g : Gate a (target M s) (target M r)) : r ∈ mixedLabels M a := by
  have goodr : 0<target M r ∧ target M r<M := by unfold Big at br;omega
  have goods : 0<target M s ∧ target M s<M := by unfold Big at bs;omega
  rcases g with h|h|h
  · by_cases lt : r<s
    · exact (mixed_sc_ordered even ha lowr lt hr hs h.swap).1
    · exact (mixed_sc_ordered even ha lows (by omega : s<r) hs hr h).2
  · exact (mixed_big ha (h.swap.big bs goodr ⟨ha.1,ha.2.1⟩)).2
  · exact (mixed_big ha (h.swap.big br goods ⟨ha.1,ha.2.1⟩)).1

#print axioms mixed_gate
end Gap
