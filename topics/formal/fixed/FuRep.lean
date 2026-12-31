import FuGate

namespace Fixed.Build
open Ratios

/-- The physical odd integer and a signed multiplier recovering an exact
    nonzero integer represented by the gate. -/
structure Rep (n : Int) where
  value : Int
  odd : Odd value
  scale : Shift
  eqn : n=scale.weight*value

theorem factor_pos (n : Int) (p : 0<n) :
    ∃ (d : Nat) (x : Int), Odd x ∧ n=2^d*x := by
  by_cases dv : (2:Int) ∣ n
  · obtain ⟨u,e⟩ := dv
    obtain ⟨d,x,hx,h⟩ := factor_pos u (by omega)
    refine ⟨d+1,x,hx,?_⟩
    rw [e,h,Int.pow_succ]
    ac_rfl
  exact ⟨0,n,⟨p,dv⟩,by simp⟩
termination_by n.toNat
decreasing_by omega

namespace Rep
variable {x y z : Int}

theorem exists_rep (ne : x≠0) : Nonempty (Rep x) := by
  by_cases p : 0<x
  · obtain ⟨d,u,h,e⟩ := factor_pos x p
    exact ⟨⟨u,h,⟨true,d⟩,e⟩⟩
  obtain ⟨d,u,h,e⟩ := factor_pos (-x) (by omega)
  refine ⟨⟨u,h,⟨false,d⟩,?_⟩⟩
  change x=-(2^d)*u
  rw [Int.neg_mul]
  omega

noncomputable def normalize (x : Int) (ne : x≠0) : Rep x :=
  Classical.choice (exists_rep ne)

def plain (h : Odd x) : Rep x :=
  ⟨x,h,Shift.one,by simp⟩

theorem absolute (p : Rep x) :
    (x.natAbs:Int) = 2^p.scale.n*p.value := by
  have h := congrArg Int.natAbs p.eqn
  rw [Int.natAbs_mul,p.scale.eval_abs] at h
  rw [h,Int.natCast_mul,Int.natCast_pow,
    Int.natAbs_of_nonneg (Int.le_of_lt p.odd.pos)]
  rfl

theorem small (p : Rep x) : p.value ≤ (x.natAbs:Int) := by
  rw [p.absolute]
  have pos : (0:Int)<2^p.scale.n := Int.pow_pos (by decide)
  exact Int.le_of_dvd (Int.mul_pos pos p.odd.pos) ⟨_,Int.mul_comm _ _⟩

theorem unit (p : Rep x) {i : Nat} (h : x=2^i) : p.value=1 := by
  have g : 0 ≤ x := by rw [h];exact Int.le_of_lt (Int.pow_pos (by decide))
  have eq := p.absolute
  rw [Int.natAbs_of_nonneg g] at eq
  obtain ⟨d,e⟩ := odd_scale (s:=p.scale.n) (t:=i) (c:=p.value) (v:=1)
    p.odd.odd (by rw [Int.mul_one]; exact eq.symm.trans h)
  have u : p.value ≤ 1 := Int.le_of_dvd (by decide)
    ⟨2^d,e.trans (Int.mul_comm _ _)⟩
  have := p.odd.pos
  omega

/-- A signed dyadic equation between three represented integers becomes
    one gate on their three stored positive odd parts. -/
theorem gate (p : Rep x) (q : Rep y) (u : Rep z) (g : Gate x y z) :
    RealGate p.value q.value u.value := by
  apply RealGate.of_gate p.odd q.odd u.odd
  obtain ⟨a,b,r,h⟩ := g
  refine ⟨a.times p.scale,b.times q.scale,r.times u.scale,?_⟩
  rw [Shift.act,Shift.act,Shift.act,Int.mul_assoc,Int.mul_assoc,Int.mul_assoc,
    ←p.eqn,←q.eqn,←u.eqn]
  exact h

theorem add (p : Rep x) (q : Rep y) (u : Rep (x+y)) :
    RealGate p.value q.value u.value :=
  p.gate q u ⟨Shift.one,Shift.one,Shift.one,by simp⟩

#print axioms exists_rep
#print axioms gate
end Rep
end Fixed.Build
