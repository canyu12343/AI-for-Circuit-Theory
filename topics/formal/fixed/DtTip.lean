import DtFour

namespace Fixed.Two
open Build Ratios

/-- A normalized first-layer value. The positive gap convention also allows
    us to treat an edge from the input as a binomial, via 1 = 2^1 - 1. -/
structure Tip where
  n : Nat
  pos : 0<n
  s : Int
  sign : s=1 ∨ s= -1

def Tip.val (p : Tip) := (2:Int)^p.n+p.s

def Tip.one : Tip := ⟨1,by decide,-1,.inr rfl⟩

@[simp] theorem Tip.unit : one.val=1 := by decide

def Positive (f : Nat → Nat) := ∀ i, 0<i → 0<f i

def Tip.move (p : Tip) (f : Nat → Nat) (u : Positive f) : Tip :=
  ⟨f p.n,u p.n p.pos,p.s,p.sign⟩

theorem Tip.stay (p : Tip) {f : Nat → Nat} (u : Positive f) (z : f p.n=p.n) :
    (p.move f u).val=p.val := by simp only [move,val,z]

theorem Tip.binary (p : Tip) : Binary p.val p.n := by
  unfold val Binary
  have := p.sign
  omega

theorem Tip.odd (p : Tip) : Odd p.val := by
  have h := monotone p.pos
  rw [Int.pow_one] at h
  have ev : (2:Int)∣2^p.n := by simpa using even_shift 1 p.n p.pos
  have a := p.sign
  unfold val
  exact ⟨by omega,by omega⟩

theorem Tip.at (p : Tip) : EqAt p.n 0 1 1 p.val := by
  simp only [EqAt,Int.pow_zero,Int.one_mul,Int.mul_one,Tip.val]
  have := p.sign
  omega

theorem Tip.real (p : Tip) : RealGate 1 1 p.val :=
  ⟨Odd.one,Odd.one,p.odd,.inl ⟨_,_,p.at⟩⟩

variable {x y : Int}

theorem odd_same (d : Dyadic x y) (ox : Odd x) (oy : Odd y) : x=y := by
  obtain ⟨p,q,h⟩ := d
  have lp := Int.mul_pos (pos p.n) ox.pos
  have lq := Int.mul_pos (pos q.n) oy.pos
  have e : 2^p.n*x=2^q.n*y := by
    unfold Shift.weight at h
    split at h <;> split at h <;> (try simp only [Int.neg_mul] at h) <;> omega
  rcases Nat.lt_trichotomy p.n q.n with z|z|z
  · exact (odd_low p.n ox (e.symm ▸ multiple y z)).elim
  · rw [z] at e
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (pos q.n)) e
  exact (odd_low q.n oy (e ▸ multiple x z)).elim

theorem dyadic_ne (d : Dyadic x y) (oy : Odd y) : x≠0 := by
  obtain ⟨p,q,h⟩ := d
  rintro rfl
  rw [Int.mul_zero] at h
  exact Int.mul_ne_zero (Atom.fromShift q).nonzero (Int.ne_of_gt oy.pos) h.symm

private theorem collapse {i j : Nat} (a : Atom i x) (b : Atom j y)
    (lt : i<j) : ∃ p : Tip, Dyadic (x+y) p.val := by
  have e : (2:Int)^i*2^(j-i)=2^j := by rw [←Int.pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have z : 0<j-i := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · refine ⟨⟨j-i,z,1,.inl rfl⟩,Shift.one,⟨true,i⟩,?_⟩
    simp [Tip.val,Shift.weight,Shift.one,Int.mul_add,e,Int.add_comm]
  · refine ⟨⟨j-i,z,-1,.inr rfl⟩,Shift.one,⟨false,i⟩,?_⟩
    simp [Tip.val,Shift.weight,Shift.one,Int.neg_mul,Int.mul_add,e]
    omega
  · refine ⟨⟨j-i,z,-1,.inr rfl⟩,Shift.one,⟨true,i⟩,?_⟩
    simp [Tip.val,Shift.weight,Shift.one,Int.mul_add,e]
    omega
  refine ⟨⟨j-i,z,1,.inl rfl⟩,Shift.one,⟨false,i⟩,?_⟩
  simp [Tip.val,Shift.weight,Shift.one,Int.neg_mul,Int.mul_add,e]
  omega

private theorem equal_atom {i : Nat} (a : Atom i x) (b : Atom i y) (ne : x+y≠0) :
    Dyadic (x+y) Tip.one.val := by
  rw [Tip.unit]
  have v : x+y=2^(i+1) ∨ x+y= -(2^(i+1)) := by
    rw [Int.pow_succ]
    unfold Atom at *
    omega
  rcases v with e|e
  · exact ⟨Shift.one,⟨true,i+1⟩,by simp [Shift.weight,Shift.one,e]⟩
  exact ⟨Shift.one,⟨false,i+1⟩,by simp [Shift.weight,Shift.one,e]⟩

theorem extract (g : Gate 1 1 x) : ∃ a : Tip, x=0 ∨ Dyadic x a.val := by
  by_cases z : x=0
  · exact ⟨Tip.one,.inl z⟩
  obtain ⟨p,q,r,e⟩ := g
  rw [Int.mul_one,Int.mul_one] at e
  have d : Dyadic x (p.weight+q.weight) := ⟨r,Shift.one,by simpa using e.symm⟩
  have a := Atom.fromShift p
  have b := Atom.fromShift q
  rcases Nat.lt_trichotomy p.n q.n with h|h|h
  · obtain ⟨u,v⟩ := collapse a b h
    exact ⟨u,.inr (d.thenEq v)⟩
  · have ne : p.weight+q.weight≠0 := by
      rw [e]
      exact Int.mul_ne_zero (Atom.fromShift r).nonzero z
    rw [h] at a
    exact ⟨Tip.one,.inr (d.thenEq (equal_atom a b ne))⟩
  obtain ⟨u,v⟩ := collapse b a h
  rw [Int.add_comm] at v
  exact ⟨u,.inr (d.thenEq v)⟩

#print axioms extract
#print axioms odd_same
end Fixed.Two
