import FsPacking

/-!
A stronger bridge independent of the number of already paid values.
If g^h≤Y≤X<g^r, at most 2r-h-1 steps suffice. Binary saves another
step. The old path can be completely arbitrary.
-/
namespace FanIn.Star
variable {g x y z r h k : Nat} {xs : List Nat}

/-- Any sufficiently small additive difference can be appended in n
batched steps. The strict threshold here will be shown to be sharp. -/
theorem Path.advance (p : Path g xs) (hg : 2≤g) {v n : Nat}
    (gap : v<g*xs.headD 1) (cap : v+1<2*g^n) :
    ∃ out, Made g xs out (xs.headD 1+v) n := by
  obtain ⟨zs,sum,old,fit⟩ := p.expand hg gap
  obtain ⟨out,h⟩ := p.batch hg rfl old (fit.capacity hg cap)
  rw [sum] at h
  exact ⟨out,h⟩

theorem Path.near (p : Path g xs) (hg : 2≤g)
    (lo : xs.headD 1≤z) (close : z<g*xs.headD 1) (hi : z<g^r) :
    ∃ out, Made g xs out z r := by
  obtain ⟨out,f⟩ := p.advance (v:=z-xs.headD 1) (n:=r) hg (by omega) (by omega)
  rw [Nat.add_sub_of_le lo] at f
  exact ⟨out,f⟩

theorem Path.near_two (p : Path 2 xs)
    (lo : xs.headD 1≤z) (close : z<2*xs.headD 1) (hi : z<2^r) :
    ∃ out, Made 2 xs out z (r-1) := by
  have pos := p.pos
  cases r with
  | zero => simp at hi; omega
  | succ r =>
    rw [Nat.pow_succ,Nat.mul_comm (2^r)] at hi
    obtain ⟨out,f⟩ := p.advance (v:=z-xs.headD 1) (n:=r) (by decide) (by omega) (by omega)
    rw [Nat.add_sub_of_le lo] at f
    exact ⟨out,f⟩

private theorem pow_three_odd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- In the ternary case only the exceptional pair Y=3^(r-1),
Z=3^r-1 can escape the r-1 greedy budget. Then first produce
Y+(Y-1)/2 from old values and double it once. -/
theorem Path.near_three (p : Path 3 xs) (large : 3≤r)
    (lo : xs.headD 1≤z) (close : z<3*xs.headD 1) (hi : z<3^r) :
    ∃ out, Made 3 xs out z (r-1) := by
  obtain ⟨m,rfl⟩ : ∃ m, r=m+2 := ⟨r-2,by omega⟩
  rw [Nat.pow_succ] at hi
  by_cases normal : z-xs.headD 1+1<2*3^(m+1)
  · obtain ⟨out,f⟩ := p.advance (by decide) (by omega) normal
    rw [Nat.add_sub_of_le lo] at f
    exact ⟨out,f⟩
  have special : xs.headD 1=3^(m+1) := by omega
  have odd := pow_three_odd (m+1)
  have big : 3≤3^m := by
    have := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤m by omega)
    simpa using this
  let v := (3^(m+1)-1)/2
  have size : v+1<2*3^m := by unfold v; rw [Nat.pow_succ]; omega
  have gap : v<3*xs.headD 1 := by unfold v; omega
  obtain ⟨mid,h⟩ := p.advance (by decide) gap size
  obtain ⟨out,f⟩ := h.path.copies h.endpt h.current (show 1<3 by decide)
  have eq : xs.headD 1+v+1*(xs.headD 1+v)=z := by unfold v; omega
  rw [eq] at f
  exact ⟨out,h.thenDo f⟩

theorem leading_room (hg : 2≤g) (base : g^h≤z) (place : g^k*z<g^r) :
    k+h<r ∧ z<g^(r-k) := by
  have step := Nat.mul_le_mul_left (g^k) base
  rw [←Nat.pow_add] at step
  have cut := (Nat.pow_lt_pow_iff_right (show 1<g by omega)).1
    (Nat.lt_of_le_of_lt step place)
  refine ⟨cut,Nat.lt_of_mul_lt_mul_left (a:=g^k) ?_⟩
  rw [←Nat.pow_add,Nat.add_sub_of_le (show k≤r by omega)]
  exact place

theorem Path.fast (p : Path g xs) (hg : 2≤g) (base : g^h≤xs.headD 1)
    (lo : xs.headD 1≤y) (hi : y<g^r) :
    ∃ out, Made g xs out y (2*r-h-1) := by
  obtain ⟨z,k,v,large,small,_,digits,eq⟩ := leading hg p.pos lo hi
  obtain ⟨step,room⟩ := leading_room (k:=k) (r:=r) hg (Nat.le_trans base large)
    (by omega)
  obtain ⟨mid,e⟩ := p.near hg large small room
  obtain ⟨out,f⟩ := e.path.digits hg e.endpt digits
  rw [←eq] at f
  exact ⟨out,(e.thenDo f).budget (by omega)⟩

theorem Path.fast_two (p : Path 2 xs) (base : 2^h≤xs.headD 1)
    (lo : xs.headD 1≤y) (hi : y<2^r) :
    ∃ out, Made 2 xs out y (2*r-h-2) := by
  obtain ⟨z,k,v,large,small,_,digits,eq⟩ := leading (by decide) p.pos lo hi
  obtain ⟨step,room⟩ := leading_room (k:=k) (r:=r) (by decide) (Nat.le_trans base large)
    (by omega)
  obtain ⟨mid,e⟩ := p.near_two large small room
  obtain ⟨out,f⟩ := e.path.digits (by decide) e.endpt digits
  rw [←eq] at f
  exact ⟨out,(e.thenDo f).budget (by omega)⟩

end FanIn.Star
