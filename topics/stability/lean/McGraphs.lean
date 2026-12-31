import McOrder

namespace ParitySeven
open Gap FreeCut
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000

variable {N t : Nat} {x y : Int}


variable {a b z : Int} {l : V}

theorem prior (c : Circuit l) (m : a∈1::l) : 0<a ∧ IsOdd a := by
  rcases List.mem_cons.mp m with rfl|u
  · exact ⟨by decide,one_odd⟩
  exact c.good _ u

theorem step {j : Nat} (c : Circuit l) (ma : a∈1::l) (mb : b∈1::l)
    (h : 1≤N) (hx : x=(2:Int)^N) (hj : 1≤j)
    (eq : x^j*a=b+z ∨ x^j*a=b-z ∨ x^j*a=z-b) (pos : 0<z) :
    Circuit (z::l) := by
  subst x
  rw [←Int.pow_mul] at eq
  have hh : 1 ≤ N*j := Nat.mul_pos h hj
  refine .push c ma mb (.inl ⟨N*j,hh,eq⟩) pos ?_
  obtain ⟨k,w⟩:=(prior c mb).2
  have t : (2:Int)^(N*j)*a=2*((2:Int)^(N*j-1)*a) := by
    rw [←Int.mul_assoc,Int.mul_comm 2,←Int.pow_succ]
    rw [show (N*j-1).succ=N*j by omega]
  have : z%2=1 := by omega
  exact ⟨z/2,by omega⟩

theorem add {j : Nat} (c : Circuit l) (ma : a∈1::l) (mb : b∈1::l)
    (h : 1≤N) (hx : x=(2:Int)^N) (hj : 1≤j)
    (eq : z=x^j*a+b) : Circuit (z::l) := by
  have p:0<(2:Int)^N:=Int.pow_pos (by decide)
  have q:0<x^j:=Int.pow_pos (by omega)
  have f:=Int.mul_pos q (prior c ma).1
  have g:=(prior c mb).1
  exact step c ma mb h hx hj (.inr (.inr (by omega))) (by omega)

theorem bankOK (h : 1≤N) (hx : x=(2:Int)^N) : Circuit (bank x) := by
  unfold bank
  refine add (a:=1) (b:=D2 x) ?_ (by simp) (by simp) h hx (show 1≤12 by decide) ?_
  refine add (a:=1) (b:=D1 x) ?_ (by simp) (by simp) h hx (show 1≤2 by decide) ?_
  refine add (a:=1) (b:=1) ?_ (by simp) (by simp) h hx (show 1≤4 by decide) ?_
  refine add (a:=1) (b:=C2 x) ?_ (by simp) (by simp) h hx (show 1≤2 by decide) ?_
  refine add (a:=C1 x) (b:=1) ?_ (by simp) (by simp) h hx (show 1≤14 by decide) ?_
  refine add (a:=1) (b:=1) ?_ (by simp) (by simp) h hx (show 1≤15 by decide) ?_
  exact .root
  all_goals simp only [Int.mul_one,D,D2,D1,C,C2,C1] <;> omega

theorem sixOK (h : 2≤N) (hx : x=(2:Int)^N) : Circuit (six x) := by
  have k:1≤N:=by omega
  have a:4≤x:=by rw [hx];exact two_mono h
  have p:=positive a
  unfold six
  refine add (a:=C x) (b:=V1 x) ?_ (by simp [bank]) (by simp) k hx (show 1≤14 by decide) (sixEq x)
  refine step (a:=C x) (b:=S x) ?_ (by simp [bank]) (by simp) k hx (show 1≤29 by decide)
    (.inl (by unfold V1;omega)) p.2.1
  refine add (a:=D x) (b:=R x) ?_ (by simp [bank]) (by simp) k hx (show 1≤39 by decide)
    (by unfold S;omega)
  refine add (a:=D x) (b:=Q x) ?_ (by simp [bank]) (by simp) k hx (show 1≤31 by decide)
    (by unfold R;omega)
  refine add (a:=P x) (b:=P x) ?_ (by simp) (by simp) k hx (show 1≤2 by decide)
    (by unfold Q;omega)
  exact step (a:=D x) (b:=C x) (bankOK k hx) (by simp [bank]) (by simp [bank]) k hx
    (show 1≤27 by decide) (.inl (by unfold P;omega)) p.1

theorem fiveOK (h : 1≤t) (hy : y=(2:Int)^t) : Circuit (five y) := by
  have a:2≤y:=by rw [hy];exact two_mono h
  have b:Circuit (bank (y^2)) := bankOK (show 1≤t*2 by omega) (by rw [hy,Int.pow_mul])
  unfold five
  refine add (a:=F y) (b:=B y) ?_ (by simp) (by simp) h hy (show 1≤28 by decide) (fiveEq y)
  refine add (a:=B y) (b:=A y) ?_ (by simp) (by simp) h hy (show 1≤3 by decide)
    (by unfold F;omega)
  refine add (a:=A y) (b:=H y) ?_ (by simp) (by simp) h hy (show 1≤4 by decide)
    (by unfold B;omega)
  refine add (a:=H y) (b:=H y) ?_ (by simp) (by simp) h hy (show 1≤23 by decide)
    (by unfold A;omega)
  exact step (a:=D (y^2)) (b:=C (y^2)) b (by simp [bank]) (by simp [bank]) h hy
    (show 1≤27 by decide) (.inr (.inl (by unfold H;omega))) (positiveH a)

#print axioms sixOK
#print axioms fiveOK
end ParitySeven
