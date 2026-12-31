import Valuations
/- Factor a positive integer as a power of two times an odd part. -/
namespace Gap

def IsOdd (x : Int) : Prop := ∃ u : Int, x = 2*u+1

theorem IsOdd.neg {x : Int} (hx : IsOdd x) : IsOdd (-x) := by
  obtain ⟨u,hu⟩ := hx
  exact ⟨-u-1,by omega⟩

theorem IsOdd.add_even {x : Int} (hx : IsOdd x) (p : Nat) (y : Int) :
    IsOdd (x+2^(p+1)*y) := by
  obtain ⟨u,hu⟩ := hx
  rw [Int.pow_succ]
  exact ⟨u+2^p*y,by grind⟩

theorem decomp_nat (n : Nat) (hn : 0 < n) :
    ∃ p : Nat, ∃ a : Int, IsOdd a ∧ (n:Int)=2^p*a := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases parity : n % 2 = 0
    · obtain ⟨p,a,hodd,he⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨p+1,a,hodd,?_⟩
      rw [Int.pow_succ]
      have h : (n:Int) = 2 * ((n/2:Nat):Int) := by omega
      grind
    · exact ⟨0,n,⟨(n/2:Nat),by omega⟩,by simp⟩

theorem decomp (x : Int) : ∃ p : Nat, ∃ a : Int, 0 < x → IsOdd a ∧ x=2^p*a := by
  by_cases pos : 0 < x
  · obtain ⟨p,a,hodd,he⟩ := decomp_nat x.natAbs (by omega)
    exact ⟨p,a,fun _ => ⟨hodd,by omega⟩⟩
  · exact ⟨0,0,fun h => False.elim (pos h)⟩

noncomputable def ν (x : Int) : Nat := Classical.choose (decomp x)
noncomputable def core (x : Int) : Int := Classical.choose (Classical.choose_spec (decomp x))

theorem odd_eq {x : Int} (h : 0<x) : IsOdd (core x) ∧ x=2^(ν x)*core x :=
  Classical.choose_spec (Classical.choose_spec (decomp x)) h

theorem fact {x a : Int} {p : Nat} (hx : 0 < x) (ho : IsOdd a) (e : x=2^p*a) :
    ν x = p ∧ core x = a := by
  obtain ⟨hod,he⟩ := odd_eq hx
  have h₁ : At x 0 (ν x) := by
    obtain ⟨z,h⟩ := hod
    exact ⟨z, by rw [Int.sub_zero, ← h]; exact he⟩
  have h₂ : At x 0 p := by
    obtain ⟨z,h⟩ := ho
    exact ⟨z, by rw [Int.sub_zero, ← h]; exact e⟩
  have hp := h₁.unique h₂
  have pos : 0<(2:Int)^p := Int.pow_pos (by decide)
  rw [hp] at he
  exact ⟨hp,(Int.mul_eq_mul_left_iff (by omega : (2:Int)^p ≠ 0)).mp (he.symm.trans e)⟩

theorem one_odd : IsOdd 1 := ⟨0,rfl⟩

theorem fact_pow (p : Nat) : ν (2^p) = p ∧ core (2^p) = 1 :=
  fact (Int.pow_pos (by decide)) one_odd (by simp)

theorem fact_shift {x : Int} (h : 0 < x) (p : Nat) : ν (2^p*x)=p+ν x := by
  obtain ⟨ho,he⟩ := odd_eq h
  exact (fact (Int.mul_pos (Int.pow_pos (by decide)) h) ho
    (by rw [Int.pow_add,Int.mul_assoc,← he])).1

theorem fact_pos_plus {p q : Nat} (lt : p < q) :
    ν (2^p+2^q) = p ∧ core (2^p+2^q) = 1+2^(q-p) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [show p+d+1-p=d+1 by omega]
  have ho := one_odd.add_even d 1
  apply fact (by have h : 0<(2:Int)^p := Int.pow_pos (by decide)
                 have k : 0<(2:Int)^(p+d+1) := Int.pow_pos (by decide)
                 omega) (by simpa using ho)
  rw [show p+d+1=p+(d+1) by omega,Int.pow_add]
  grind

theorem fact_pos_minus {p q : Nat} (lt : p < q) :
    ν (2^q-2^p) = p ∧ core (2^q-2^p) = 2^(q-p)-1 := by
  have pos := Int.pow_lt_pow_of_lt (a:=2) (by decide) lt
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [show p+d+1-p=d+1 by omega]
  have ho := one_odd.neg.add_even d 1
  apply fact (by omega) (by simp only [Int.mul_one] at ho; exact (by rw [show (2:Int)^(d+1)-1=-1+2^(d+1) by omega]; exact ho))
  rw [show p+d+1=p+(d+1) by omega,Int.pow_add]
  grind

theorem pow_eq {p q : Nat} (he : (2:Int)^p = 2^q) : p=q := by
  have h := congrArg ν he
  rwa [(fact_pow p).1,(fact_pow q).1] at h

#print axioms fact_pos_minus
end Gap
