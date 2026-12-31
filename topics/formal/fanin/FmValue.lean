import FmSide

/-!
Tap positions are absolute counts of remaining full steps, not relative
shifts. Lists run from the least significant group to the most significant.
A group's first tap is consumed unshifted, and the remaining taps use old
powers. The only shifts here are in the mathematical expression for values.
-/
namespace FanIn.Mixed
open FanIn.Tail

structure Tap where
  pos : Nat
  value : Nat

structure Group where
  first : Tap
  more : List Tap
  steps : Nat

def Group.pos (c : Group) : Nat := c.first.pos
def Group.width (c : Group) : Nat := c.more.length+1
def Group.slots (c : Group) : List Tap := c.first::c.more

def scaled (g cut : Nat) (ts : List Tap) : List Nat :=
  ts.map fun z => g^(z.pos-cut)*z.value

def Group.inputs (g : Nat) (c : Group) : List Nat :=
  c.first.value :: scaled g c.pos c.more

def Group.mass (g : Nat) (c : Group) : Nat :=
  (scaled g 0 c.slots).sum

def Group.Valid (g : Nat) (c : Group) : Prop :=
  c.more.length=(g-1)*c.steps ∧ ∀ z∈c.more, c.pos≤z.pos

def Group.Stored (g : Nat) (net : Graph) (d : Nat) (c : Group) : Prop :=
  ∀ y∈c.inputs g, Ready net d y

def Ordered (S : Nat) : Nat → List Group → Prop
  | cut, [] => cut ≤ S
  | cut, c::cs => cut ≤ c.pos ∧ Ordered S c.pos cs

def sideCount (cs : List Group) : Nat := (cs.map Group.steps).sum
def slots (cs : List Group) : Nat := (cs.map Group.width).sum

/-- Real chronological nested expression. Recursion visits higher groups
first, so cut is the number of full steps left after the current run. -/
def run (g S x : Nat) : Nat → List Group → Nat
  | cut, [] => g^(S-cut)*x
  | cut, c::cs => g^(c.pos-cut)*((g-1)*run g S x c.pos cs+(c.inputs g).sum)

/-- Value immediately after an insertion, before the next full step. -/
def emitted (g S x : Nat) (c : Group) (cs : List Group) : Nat :=
  (g-1)*run g S x c.pos cs+(c.inputs g).sum

/-- Explicit contribution of the groups with starting group index i. -/
def pattern (g : Nat) : Nat → List Group → Nat
  | _, [] => 0
  | i, c::cs => (g-1)^i*c.mass g + pattern g (i+1) cs

def radix (g S : Nat) (cs : List Group) : Nat := g^S*(g-1)^cs.length

variable {g cut S x i : Nat} {c : Group} {cs : List Group}

theorem Ordered.bound (h : Ordered S cut cs) : cut ≤ S := by
  induction cs generalizing cut with
  | nil => exact h
  | cons c cs ih => exact Nat.le_trans h.1 (ih h.2)

theorem shift_sum (ts : List Tap) (p : ∀ z∈ts, cut≤z.pos) :
    g^cut*(scaled g cut ts).sum=(scaled g 0 ts).sum := by
  induction ts with
  | nil => simp [scaled]
  | cons z ts ih =>
    have hz := p _ (List.mem_cons_self ..)
    have rest := ih fun u hu => p u (List.mem_cons_of_mem _ hu)
    simp only [scaled,List.map_cons,List.sum_cons,Nat.sub_zero] at rest ⊢
    rw [Nat.mul_add,rest,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hz]

theorem Group.mass_eq (h : c.Valid g) :
    g^c.pos*(c.inputs g).sum=c.mass g := by
  rw [Group.inputs,List.sum_cons,Nat.mul_add,shift_sum c.more h.2]
  simp [Group.mass,Group.slots,Group.pos,scaled]

theorem slot_account (h : ∀ c∈cs, c.Valid g) :
    slots cs=cs.length+(g-1)*sideCount cs := by
  induction cs with
  | nil => simp [slots,sideCount]
  | cons c cs ih =>
    have eq := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hc := (h _ (List.mem_cons_self ..)).1
    simp only [slots,sideCount,List.map_cons,List.sum_cons,List.length_cons,
      Group.width,Nat.mul_add] at eq ⊢
    omega

/-- Shift by one group in the explicit expression. -/
theorem pattern_step (cs : List Group) (i : Nat) :
    pattern g (i+1) cs=(g-1)*pattern g i cs := by
  induction cs generalizing i with
  | nil => simp [pattern]
  | cons c cs ih =>
    rw [pattern,pattern,ih (i+1),Nat.mul_add,Nat.pow_succ,Nat.mul_comm ((g-1)^i),
      Nat.mul_assoc]

theorem run_eq (ord : Ordered S cut cs) (good : ∀ c∈cs, c.Valid g) :
    g^cut*run g S x cut cs = radix g S cs*x + pattern g 0 cs := by
  induction cs generalizing cut with
  | nil =>
    rw [run,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le ord.bound]
    simp [radix,pattern]
  | cons c cs ih =>
    have recEq := ih ord.2 (fun r hr => good _ (List.mem_cons_of_mem _ hr))
    have mass := Group.mass_eq (good _ (List.mem_cons_self ..))
    rw [run,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le ord.1,Nat.mul_add,mass,
      Nat.mul_left_comm (g^c.pos) (g-1),recEq,Nat.mul_add,pattern,pattern_step]
    simp only [radix,List.length_cons,Nat.pow_zero,Nat.one_mul,Nat.pow_succ]
    ac_rfl

theorem block_eq (ord : Ordered S 0 cs) (good : ∀ c∈cs, c.Valid g) :
    run g S x 0 cs = radix g S cs*x + pattern g 0 cs := by
  simpa using run_eq (x:=x) ord good

end FanIn.Mixed
