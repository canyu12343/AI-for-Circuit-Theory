import GpRule

namespace Fixed.Tri.Provide
open Build

def negTail (k : Nat) : Int := 2^k-1
def shared := F g₁+2^r*F g₂

theorem minus {n : Nat} (hn : 0<n) : AtShift n 1 1 (negTail n) := by
  have a := (first hn).out.odd
  have b : (1:Int)<2^n := by
    rw [←Int.pow_zero (2:Int)]
    exact Int.pow_lt_pow_of_lt (by decide) hn
  have o : Odd (negTail n) := by
    unfold F at a
    unfold negTail
    exact ⟨by omega,by omega⟩
  exact leftOp Odd.one Odd.one o (.inr (.inl (by simp [negTail])))

theorem lock_small {x : Nat} (hx : c<x) :
    AtShift c (F x) (negTail (x-c)) (F c) := by
  have hc : 0<c := by decide
  refine rightOp (first (show 0<x by omega)).out
    (minus (Nat.sub_pos_of_lt hx)).real.out (first hc).out (.inr (.inr ?_))
  rw [negTail,Int.mul_sub,Int.mul_one,←Int.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hx),
    F,F,Int.pow_zero,Int.one_mul]
  omega

theorem make_shared : AtShift r (F g₁) (F g₂) shared :=
  join (first (d:=g₁) (by decide)).out (first (d:=g₂) (by decide)).out
    (show 0<r by decide)

theorem link_word (i : Nat) : P i=shared+2^e i*F c := by
  rw [shared,pair_eval',pair_eval']
  simp only [P,link,binary_cons,binary_nil,Int.pow_zero,Int.add_zero,F,Int.add_assoc]

theorem lock (i : Nat) : AtShift (e i) shared (F c) (P i) := by
  rw [link_word]
  exact join make_shared.real.out (first (d:=c) (by decide)).out (e_pos _)

theorem twice_plus {x : Nat} (hx : 0<x) :
    AtShift x (F x) (F x) (negTail (2*x)) := by
  have o := (first hx).out
  refine leftOp o o (minus (show 0<2*x by omega)).real.out (.inr (.inl ?_))
  rw [pair_eval',F,Int.pow_zero,Int.one_mul,negTail,Nat.two_mul]
  omega

theorem twice_minus {x : Nat} (hx : 0<x) :
    AtShift x (negTail x) (negTail x) (negTail (2*x)) := by
  have o := (minus hx).real.out
  refine leftOp o o (minus (show 0<2*x by omega)).real.out (.inl ?_)
  rw [negTail,negTail,Int.mul_sub,Int.mul_one,←Int.pow_add,Int.pow_zero,Int.one_mul,
    Nat.two_mul]
  omega

theorem test_word (m j : Nat) : T m j=F (d m j)+2^s m j*F (h m j) := by
  rw [pair_eval']
  simp only [T,ask,binary_cons,binary_nil,Int.pow_zero,Int.add_zero,F,Int.add_assoc]

theorem d_lt_s (m j : Nat) (hj : j<2*m) : d m j<s m j := by
  unfold d s Q
  omega

theorem last_gate {m j u y : Nat} (hj : j<2*m)
    (hu : 0<u) (hy : 0<y) (e : 2*u=y+d m j) :
    AtShift (d m j) (negTail (2*u)) (F y+2^(s m j-d m j)*F (h m j)) (T m j) := by
  have p := (first hy).out
  have a := d_lt_s m j hj
  have q := (joined p (first (h_pos m j)).out (Nat.sub_pos_of_lt a)).out
  refine rightOp (minus (show 0<2*u by omega)).real.out q (T_odd m j).1 (.inr (.inl ?_))
  rw [Int.pow_zero,Int.one_mul,test_word,negTail,Int.mul_add,pair_eval',
    ←Int.mul_assoc,←Int.pow_add,Nat.add_sub_of_le (Nat.le_of_lt a),
    Nat.add_comm (d m j),←e]
  unfold F
  omega

#print axioms lock_small
#print axioms twice_minus
#print axioms last_gate
end Fixed.Tri.Provide
