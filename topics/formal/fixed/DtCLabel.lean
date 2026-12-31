import DtMetrics

namespace Fixed.Two.Cut
open Build Ratios

def Pol (s : Int) := s=1 ∨ s= -1

theorem Pol.mul {s t : Int} (a : Pol s) (b : Pol t) : Pol (s*t) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> unfold Pol <;> decide

theorem Pol.sq {s : Int} (a : Pol s) : s*s=1 := by
  rcases a with rfl|rfl <;> decide

theorem Pol.shift {s : Int} (a : Pol s) : ∃ g : Shift, g.weight=s := by
  rcases a with rfl|rfl
  · exact ⟨⟨true,0⟩,rfl⟩
  exact ⟨⟨false,0⟩,rfl⟩

def label (d : Nat) (s : Int) := (2:Int)^d-s

theorem label_odd {d : Nat} {s : Int} (u : 0<d) (a : Pol s) : Odd (label d s) := by
  exact (⟨d,u,-s,by unfold Pol at a;omega⟩ : Tip).odd

private theorem ordered {u v : Nat} {s t r : Int} {n : Nat} {a b : Shift}
    (le : v≤u) (bt : Pol t)
    (e : a.weight*(2^u+s)+b.weight*(2^v+t)=2^n*r)
    (c : a.weight*s+b.weight*t=0 ∨ a.weight*2^u+b.weight*2^v=0) :
    Dyadic r (label (delta u v) (s*t)) := by
  have z : (2:Int)^u=2^v*2^delta u v := by
    rw [←Int.pow_add,show v+delta u v=u by unfold delta;omega]
  simp only [Int.mul_add] at e
  rcases c with lo|hi
  · have t1 := congrArg (fun w => w*t) lo
    simp only [Int.add_mul,Int.mul_assoc,bt.sq,Int.mul_one,Int.zero_mul] at t1
    have b0 : b.weight= -(a.weight*(s*t)) := by omega
    refine ⟨⟨true,n⟩,a.times ⟨true,v⟩,?_⟩
    rw [Shift.act]
    change 2^n*r=a.weight*2^v*(2^delta u v-s*t)
    rw [Int.mul_sub,Int.mul_assoc,←z,
      show a.weight*2^v*(s*t) = a.weight*(s*t)*2^v by ac_rfl]
    have t2 := congrArg (fun w => w*2^v) b0
    simp only [Int.neg_mul] at t2
    omega
  have b0 : b.weight= -(a.weight*2^delta u v) := by
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (pos v))
    rw [Int.neg_mul,Int.mul_assoc,Int.mul_comm ((2:Int)^delta u v),←z]
    omega
  have bt' : Pol (-t) := by unfold Pol at *;omega
  obtain ⟨k,ke⟩ := bt'.shift
  refine ⟨⟨true,n⟩,a.times k,?_⟩
  rw [Shift.act,ke]
  change 2^n*r=a.weight*(-t)*(2^delta u v-s*t)
  rw [Int.mul_sub,show a.weight*(-t)*2^delta u v=b.weight*t by
    rw [b0,Int.neg_mul,Int.mul_neg,Int.neg_mul];ac_rfl,
    show a.weight*(-t)*(s*t)= -(a.weight*s) by
      rw [Int.mul_neg,Int.neg_mul,show a.weight*t*(s*t)=a.weight*s*(t*t) by ac_rfl,
        bt.sq,Int.mul_one]]
  omega

/-- The sign product is part of the forced label on a selected long edge. -/
theorem identify {w : Nat} {p q : Tip} {t : Int} (g : Gate p.val q.val t)
    (ask : Ask w t) (big : w+2<p.n ∨ w+2<q.n) :
    0<delta p.n q.n ∧ delta p.n q.n≤w ∧ t=label (delta p.n q.n) (p.s*q.s) := by
  obtain ⟨a,b,n,e⟩ := g.scalePos
  have sg : ∀ (u : Shift) (v : Tip), Atom u.n (u.weight*v.s) := by
    intro u v
    have h := Atom.fromShift u
    rcases v.sign with z|z
    · rwa [z,Int.mul_one]
    rw [z,Int.mul_neg,Int.mul_one]
    unfold Atom at *
    omega
  have m : Match a.n b.n p.n q.n n w (a.weight*p.s) (b.weight*q.s)
      (a.weight*2^p.n) (b.weight*2^q.n) t :=
    ⟨sg a p,sg b q,(Atom.fromShift a).scale p.n,
      (Atom.fromShift b).scale q.n,p.pos,q.pos,ask,by
        simpa only [Tip.val,Int.mul_add] using e⟩
  obtain ⟨z,l,bn⟩ := m.long big
  refine ⟨l,bn.bound ask,odd_same ?_ ask.odd
    (label_odd l (Pol.mul p.sign q.sign))⟩
  unfold Tip.val at e
  unfold Match.Aligned at z
  rcases Nat.le_total q.n p.n with u|u
  · exact ordered u q.sign e (by omega)
  rw [delta_symm,Int.mul_comm p.s]
  exact ordered u p.sign ((Int.add_comm _ _).trans e) (by omega)

#print axioms identify
end Fixed.Two.Cut
