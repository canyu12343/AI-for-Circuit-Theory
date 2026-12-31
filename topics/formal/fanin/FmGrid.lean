import FmBlock

/-! Absolute positions in consecutive windows. All exponents used by
the physical proof will be nonnegative differences of positions. -/
namespace FanIn.Mixed
open FanIn.Tail

def Window (d W i : Nat) (t : Tap) : Prop :=
  i*d≤t.pos ∧ t.pos<i*d+W

def Grid (d W : Nat) : Nat → List Tap → Prop
  | _, [] => True
  | i, z::zs => Window d W i z ∧ Grid d W (i+1) zs

def Packed (d W S : Nat) : Nat → List Group → Prop
  | i, [] => S=i*d
  | i, c::cs => Grid d W i c.slots ∧ Packed d W S (i+c.width) cs

variable {d W S cut i g V time k : Nat} {ts : List Tap} {z : Tap}
  {c : Group} {cs : List Group} {net : Graph}

theorem Grid.bounds (h : Grid d W i ts) (hz : z∈ts) :
    i*d≤z.pos ∧ z.pos<(i+ts.length-1)*d+W := by
  induction ts generalizing i with
  | nil => simp at hz
  | cons t ts ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp hz with eq|mem
    · subst z
      have ww : Window d W i t := h.1
      have le := Nat.mul_le_mul_right d (show i≤i+(ts.length+1)-1 by omega)
      unfold Window at ww
      omega
    · obtain ⟨lo,hi⟩ := ih h.2 mem
      rw [Nat.succ_mul] at lo
      rw [show i+(ts.length+1)-1=i+1+ts.length-1 by omega]
      omega

theorem Grid.first (h : Grid d W i c.slots) : i*d≤c.pos ∧ c.pos<i*d+W := h.1

theorem Grid.relative (h : Grid d W i c.slots) (dw : W≤d) (hz : z∈c.more) :
    c.pos≤z.pos ∧ z.pos-c.pos < c.more.length*d+W := by
  have tail : Grid d W (i+1) c.more := h.2
  have first := Grid.first h
  obtain ⟨lo,hi⟩ := tail.bounds hz
  rw [Nat.succ_mul] at lo
  rw [show i+1+c.more.length-1=i+c.more.length by omega,Nat.add_mul] at hi
  omega

theorem Packed.height (h : Packed d W S i cs) : S=(i+slots cs)*d := by
  induction cs generalizing i with
  | nil => simpa [slots] using (show S=i*d from h)
  | cons c cs ih =>
    simpa only [slots,List.map_cons,List.sum_cons,Nat.add_assoc] using ih h.2

theorem Packed.order (h : Packed d W S i cs) (dw : W≤d) (lo : cut≤i*d) :
    Ordered S cut cs := by
  induction cs generalizing i cut with
  | nil =>
    have hh : S=i*d := h
    exact show cut≤S by omega
  | cons c cs ih =>
    have first := Grid.first h.1
    have next : (i+c.width)*d=i*d+(c.more.length*d+d) := by
      rw [Nat.add_mul,Group.width,Nat.succ_mul]
    exact ⟨by omega,ih h.2 (by omega)⟩

theorem Packed.perGroup {P : Group → Prop}
    (h : Packed d W S i cs) (make : ∀ c∈cs, ∀ j, Grid d W j c.slots → P c) :
    ∀ c∈cs, P c := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with eq|old
    · subst r
      exact make _ (List.mem_cons_self ..) _ h.1
    · exact ih h.2 (fun _ hm => make _ (List.mem_cons_of_mem _ hm)) _ old

theorem Packed.valid (h : Packed d W S i cs) (dw : W≤d)
    (lengths : ∀ c∈cs, c.more.length=(g-1)*c.steps) :
    ∀ c∈cs, c.Valid g :=
  h.perGroup fun _ hm _ lay => ⟨lengths _ hm,fun _ ht => (lay.relative dw ht).1⟩

end FanIn.Mixed
