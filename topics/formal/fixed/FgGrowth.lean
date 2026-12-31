import FgStep

namespace Fixed.Low
open Ratios
private def signed (s : Bool) (a : Int) := if s then a else -a

private theorem sign_shift (s : Shift) (k : Nat) (a : Int) :
    s.weight * (2^k*a) = signed s.sign a * 2^(s.n+k) := by
  simp only [Shift.weight,signed,Int.pow_add]
  split
  · ac_rfl
  · rw [Int.neg_mul,Int.neg_mul];congr 1;ac_rfl

private theorem s_odd {a : Int} (ha : a%2=1) (s : Bool) : signed s a%2=1 := by
  cases s <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem s_abs (a : Int) (s : Bool) : (signed s a).natAbs = a.natAbs := by
  cases s <;> simp [signed]


theorem unit_lemma : ∀ l, (unit l)%2=1 ∧ (unit l).natAbs<2^36 := by decide

theorem Direction.enc {l r' : Axis} {x e : Int} (h : Direction l r' x e) :
    Encodes x e 36 := by
  obtain ⟨a,b,r,g,eq⟩ := h
  obtain ⟨hu,pu⟩ := unit_lemma l
  obtain ⟨hv,pv⟩ := unit_lemma r'
  rw [show unit l=2^0*unit l by simp,show unit r'=2^0*unit r' by simp,sign_shift,sign_shift] at eq
  by_cases sr : r.sign = true
  · simp only [Shift.weight,sr,ite_true] at eq
    refine ⟨signed a.sign (unit l),signed b.sign (unit r'),0,0,a.n+0,b.n+0,r.n,
      s_odd hu _,s_odd hv _,by rw [s_abs];exact pu,by rw [s_abs];exact pv,
      Nat.zero_le _,Nat.zero_le _,?_,by omega⟩
    rw [Int.mul_comm,←eq]
  · simp only [Shift.weight,sr,Bool.false_eq_true,ite_false,Int.neg_mul] at eq
    refine ⟨-signed a.sign (unit l),-signed b.sign (unit r'),0,0,a.n+0,b.n+0,r.n,
      ?_,?_,by rw [Int.natAbs_neg,s_abs];exact pu,by rw [Int.natAbs_neg,s_abs];exact pv,
      Nat.zero_le _,Nat.zero_le _,?_,by omega⟩
    · have := s_odd hu a.sign;omega
    · have := s_odd hv b.sign;omega
    · rw [Int.neg_mul,Int.neg_mul,Int.mul_comm x]
      omega


namespace Guide
variable {N : Net} (P : Guide N) {m w : Nat}

private theorem lastBound (e u t q c : Int) (w : Nat)
    (a : -26730*(t-1) ≤ 3*(e-u)-(t-c)*q)
    (b : 3*(e-u)-(t-c)*q ≤ 26730*(t-1))
    (eq : q=32768 ∨ q= -32768) (ac : c=1 ∨ c= -1)
    (eu : -33000≤u ∧ u≤33000) (h : e.natAbs ≤ max w 36 + 36) :
    2000*t ≤ (w:Int)+35072 := by
  rcases eq with f|f <;> rw [f] at a b <;> omega

include P in
theorem width (h : N.Run Gate m) (ok : N.Has m)
    (val : (N.X m).natAbs < 2^w) : 2000*2^m ≤ w+35072 := by
  obtain ⟨e,d,a,b⟩ := P.approx h ok m (Nat.le_refl _)
  have u := exponent_bound d.enc val
  have side : -33000≤P.U m ∧ P.U m≤33000 := by
    unfold U; split
    · exact P.smallU
    · exact P.smallV
  have c : alt m=1 ∨ alt m= -1 := by unfold alt;split <;> simp
  unfold margin at a b
  rw [←Int.neg_mul] at a
  have s := lastBound _ _ _ _ _ w a b P.loop c side u
  rw [show (2:Int)^m=(↑((2:Nat)^m):Int) from (Int.natCast_pow 2 m).symm] at s
  omega
end Guide

theorem forced {N : Net} {m w : Nat} (h : N.Run Gate m) (ok : N.Has m)
    (val : (N.X m).natAbs < 2^w) : 2000*2^m ≤ w+35072 := by
  obtain ⟨P⟩ := guide h ok
  exact P.width h ok val

#print axioms forced
end Fixed.Low
