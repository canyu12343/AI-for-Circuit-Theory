import FmResidue

namespace FanIn.Mixed
open FanIn.Tail

variable {g d W a S i V x cut time t base : Nat} {net : Graph}
  {c r lower : Group} {pre cs : List Group} {bs before : List Block}
  {b : Block} {s : Tap} {ts : List Tap}

/-- Dropping earlier groups in the mathematical list is dropping later
gates in the chronological schedule. The input timing does not change. -/
theorem Harvest.suffix (h : Harvest g S x base net cut (pre++cs)) :
    ∃ k, Harvest g S x base net k cs := by
  induction pre generalizing cut with
  | nil => exact ⟨cut,h⟩
  | cons p pre ih => exact ih h.1

theorem Packed.suffix (h : Packed d W S i (pre++cs)) :
    Packed d W S (i+slots pre) cs := by
  induction pre generalizing i with
  | nil => simpa [slots] using h
  | cons p pre ih =>
    simpa only [slots,List.map_cons,List.sum_cons,Nat.add_assoc] using ih h.2

theorem Recovered.suffix (h : Recovered g x base net (before++bs)) :
    Recovered g x base net bs := by
  induction before with
  | nil => exact h
  | cons p before ih => exact ih h.1

theorem duration_suffix (before : List Block) :
    duration bs≤duration (before++bs) := by
  simp only [duration,List.map_append,List.sum_append]
  omega

/-- A lower group of sufficient width certifies the harvest of every
power requested for the following higher group. -/
theorem Packed.room (lay : Packed d W S i (lower::c::cs))
    (enough : V+W≤lower.width*d) : V≤c.pos-lower.pos := by
  have start := (Grid.first lay.1).2
  have stop := (Grid.first lay.2.1).1
  rw [Nat.add_mul] at stop
  omega

theorem Harvest.powers (har : Harvest g S x base net cut (c::cs))
    (endTime : base+S+(c::cs).length≤time)
    (order : c.pos≤S) (room : V≤c.pos-cut) :
    Powers g net time V (emitted g S x c cs) := by
  intro v hv
  have h := har.2 v (by omega)
  rw [List.length_cons] at endTime
  exact h.later (by omega)

theorem Harvest.long (har : Harvest g S x base net cut (pre++lower::c::cs))
    (endTime : base+S+(pre++lower::c::cs).length≤time)
    (lay : Packed d W S i (pre++lower::c::cs)) (dw : W≤d)
    (enough : V+W≤lower.width*d) (form : c.more=s::ts) (fit : a+W≤2*d) :
    Powers g net time V (emitted g S x c cs) ∧
    emitted g S x c cs % g^a = (c.first.value + g^(s.pos-c.pos)*s.value) % g^a := by
  obtain ⟨_,h⟩ := har.suffix
  have l := lay.suffix
  have ord : Ordered S 0 (lower::c::cs) := l.order dw (Nat.zero_le _)
  have top : c.pos≤S := Ordered.bound ord.2.2
  refine ⟨Harvest.powers h.1 ?_ top (l.room enough),long_low l.2 form fit⟩
  rw [List.length_append,List.length_cons] at endTime
  omega

theorem Harvest.short (har : Harvest g S x base net cut (pre++c::r::cs))
    (endTime : base+S+(pre++c::r::cs).length≤time)
    (lay : Packed d W S i (pre++c::r::cs)) (dw : W≤d)
    (f : c.more=[]) (e : r.more=[]) (fit : a+W≤2*d) :
    Ready net time (emitted g S x c (r::cs)) ∧
    emitted g S x c (r::cs) % g^a =
      (c.first.value + (g-1)*g^(r.pos-c.pos)*r.first.value) % g^a := by
  obtain ⟨_,h⟩ := har.suffix
  have l := lay.suffix
  have ord : Ordered S 0 (c::r::cs) := l.order dw (Nat.zero_le _)
  have top : c.pos≤S := Ordered.bound ord.2
  refine ⟨Powers.basic (Harvest.powers h ?_ top (Nat.zero_le _)),short_low l f e fit dw⟩
  rw [List.length_append] at endTime
  omega

end FanIn.Mixed
