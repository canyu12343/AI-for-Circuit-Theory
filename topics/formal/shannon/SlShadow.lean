import SlMod
namespace Shift.Count

/-- x and the simulated coefficient a agree up to a signed wire shift. -/
def Shadow (n : Nat) (x a : Int) : Prop :=
  ∃ s p, EqR n x (scale s p a)

variable {n : Nat} {x y a b : Int}

theorem shadow_self (x : Int) : Shadow n x x :=
  ⟨false,0,by rw [no_scale]⟩

theorem EqR.thenShadow (h : EqR n x y) (k : Shadow n y a) : Shadow n x a := by
  obtain ⟨s,p,e⟩ := k
  exact ⟨s,p,h.trans e⟩

theorem Shadow.push (h : Shadow n x a) (s : Bool) (p : Nat) :
    Shadow n (scale s p x) a := by
  obtain ⟨t,q,e⟩ := h
  exact ⟨s ^^ t,p+q,by rw [← double_scale]; exact e.scale s p⟩

theorem shadow_pull (hp : 0 < n) (s : Bool) (p : Nat)
    (h : Shadow n (scale s p x) a) : Shadow n x a :=
  (scale_cancel hp s p x).symm.thenShadow (h.push s (invIndex n p))

def slot (n : Nat) (s : Bool) (p : Nat) := if s then n+p else p

def wire (n i : Nat) (x : Int) : Int :=
  if i < n then scale false i x else scale true (i-n) x

theorem slot_range {p : Nat} (s : Bool) (hp : p < n) : slot n s p < 2*n := by
  cases s <;> simp [slot] <;> omega

theorem wire_slot {p : Nat} (s : Bool) (hp : p < n) (x : Int) :
    wire n (slot n s p) x = scale s p x := by
  cases s with
  | false => simp [slot,wire,hp]
  | true => simp [slot,wire, Nat.not_lt.mpr (Nat.le_add_right n p)]

theorem Shadow.bound (h : Shadow n x a) (hp : 0 < n) :
    ∃ i, i < 2*n ∧ EqR n x (wire n i a) := by
  obtain ⟨s,p,e⟩ := h
  have hp' := Nat.mod_lt p hp
  refine ⟨slot n s (p%n),slot_range s hp',?_⟩
  rw [wire_slot s hp']
  exact e.trans (scale_cut n p s a)

def opR (n : Nat) (i : Nat) (a b : Int) := a + wire n i b

theorem Shadow.plus (left : Shadow n x a) (right : Shadow n y b) (hp : 0 < n) :
    ∃ i, i < 2*n ∧ Shadow n (x+y) (opR n i a b) := by
  obtain ⟨s,p,e⟩ := left
  let q := invIndex n p
  have h : EqR n (scale s q x) a :=
    (e.scale s q).trans (scale_cancel hp s p a)
  obtain ⟨i,hi,r⟩ := (right.push s q).bound hp
  refine ⟨i,hi,shadow_pull hp s q ?_⟩
  have v : scale s q (x+y) = scale s q x + scale s q y := by
    simp only [scale,Int.mul_add]
  rw [v]
  exact (h.add r).thenShadow (shadow_self _)

end Shift.Count
