import FmSupply

/-! Prefix isolation is exact divisibility. No bound on prefix values,
no independence, and no carry restrictions on the labels are needed. -/
namespace FanIn.Mixed

variable {d W a S i g cut stop x : Nat} {ts : List Tap} {s : Tap}
  {c r : Group} {cs : List Group}

theorem factor_power {p : Nat} (le : a≤p) (y : Nat) : g^a ∣ g^p*y := by
  refine ⟨g^(p-a)*y,?_⟩
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le le]

theorem Grid.high (h : Grid d W i ts) (lo : cut+a≤i*d) :
    g^a ∣ (scaled g cut ts).sum := by
  induction ts generalizing i with
  | nil => simp [scaled]
  | cons z ts ih =>
    have low := (show Window d W i z from h.1).1
    change g^a ∣ g^(z.pos-cut)*z.value+(scaled g cut ts).sum
    apply Nat.dvd_add (factor_power (by omega) _)
    apply ih h.2
    rw [Nat.succ_mul]
    omega

theorem Packed.high (h : Packed d W S i cs) (lo : cut+a≤i*d) :
    g^a ∣ run g S x cut cs := by
  cases cs with
  | nil =>
    have eq : S=i*d := h
    exact factor_power (by omega : a≤S-cut) _
  | cons t ts =>
    have low := (Grid.first h.1).1
    exact factor_power (by omega : a≤t.pos-cut) _

/-- Reinsert a run of full steps when moving the cut. -/
theorem shift_run (le : cut≤stop) (h : Ordered S stop cs) :
    g^(stop-cut)*run g S x stop cs=run g S x cut cs := by
  cases cs with
  | nil =>
    have := h.bound
    rw [run,run,←Nat.mul_assoc,←Nat.pow_add,show stop-cut+(S-stop)=S-cut by omega]
  | cons t ts =>
    have : stop≤t.pos := h.1
    rw [run,run,←Nat.mul_assoc,←Nat.pow_add,show stop-cut+(t.pos-stop)=t.pos-cut by omega]

/-- Two-slot separation suffices even if the second slot is the last
one. Larger incoming prefixes can be arbitrary positive integers. -/
theorem Grid.two (h : Grid d W i c.slots) (fit : a+W≤2*d) :
    c.pos+a≤(i+2)*d := by
  have p := (Grid.first h).2
  rw [Nat.add_mul]
  omega

theorem long_factor (lay : Packed d W S i (c::cs)) (form : c.more=s::ts)
    (fit : a+W≤2*d) :
    ∃ y, emitted g S x c cs =
      c.first.value + g^(s.pos-c.pos)*s.value + g^a*y := by
  have ht := Grid.two lay.1 fit
  have grid : Grid d W (i+1) c.more := lay.1.2
  rw [form] at grid
  have rise : Grid d W (i+2) ts := grid.2
  have head : Packed d W S (i+c.width) cs := lay.2
  have le := Nat.mul_le_mul_right d (show i+2≤i+c.width by
    rw [Group.width,form,List.length_cons]
    omega)
  obtain ⟨u,hu⟩ := rise.high (g:=g) ht
  obtain ⟨v,hv⟩ := head.high (g:=g) (x:=x) (Nat.le_trans ht le)
  refine ⟨u+(g-1)*v,?_⟩
  rw [emitted,Group.inputs,form,List.sum_cons,hv]
  change (g-1)*(g^a*v)+(c.first.value+(g^(s.pos-c.pos)*s.value+
    (scaled g c.pos ts).sum))=_
  rw [hu,Nat.mul_add (g^a)]
  ac_rfl


theorem short_input (h : c.more=[]) : (c.inputs g).sum=c.first.value := by
  simp [Group.inputs,h,scaled]

/-- With two singleton groups the higher tap has factor g-1. -/
theorem short_factor (lay : Packed d W S i (c::r::cs)) (f : c.more=[])
    (e : r.more=[]) (fit : a+W≤2*d) (dw : W≤d) :
    ∃ y, emitted g S x c (r::cs) =
      c.first.value + (g-1)*g^(r.pos-c.pos)*r.first.value + g^a*y := by
  have ht := Grid.two lay.1 fit
  have after : Packed d W S (i+2) cs := by
    simpa only [Group.width,f,e,List.length_nil,Nat.zero_add] using lay.2.2
  have ord : Ordered S 0 (c::r::cs) := lay.order dw (Nat.zero_le _)
  have move := shift_run (g:=g) (x:=x) ord.2.1 ord.2.2
  obtain ⟨v,hv⟩ := after.high (g:=g) (x:=x) ht
  refine ⟨(g-1)*((g-1)*v),?_⟩
  rw [emitted,run,short_input f,short_input e,Nat.mul_add (g^(r.pos-c.pos)),
    Nat.mul_left_comm (g^(r.pos-c.pos)) (g-1),move,hv,Nat.mul_add (g-1)]
  ac_rfl

theorem low_mod {y z u v : Nat} (h : y=z+v*u) : y%v=z%v := by
  rw [h,Nat.add_mul_mod_self_left]

theorem long_low (lay : Packed d W S i (c::cs)) (form : c.more=s::ts)
    (fit : a+W≤2*d) :
    emitted g S x c cs % g^a =
      (c.first.value + g^(s.pos-c.pos)*s.value) % g^a := by
  obtain ⟨_,h⟩ := long_factor (g:=g) (x:=x) lay form fit
  exact low_mod h

theorem short_low (lay : Packed d W S i (c::r::cs)) (f : c.more=[])
    (e : r.more=[]) (fit : a+W≤2*d) (dw : W≤d) :
    emitted g S x c (r::cs) % g^a =
      (c.first.value + (g-1)*g^(r.pos-c.pos)*r.first.value) % g^a := by
  obtain ⟨_,h⟩ := short_factor (g:=g) (x:=x) lay f e fit dw
  exact low_mod h

end FanIn.Mixed
