import SdTail

/-! A coefficient DAG with relative shifts and exact right divisions.
The unfolded predicate permits signed, even intermediates as well.
No normalization assumption is used in the lower bound. -/

namespace Shift.Depth

def signed (neg : Bool) (x : Int) : Int := if neg then -x else x

/-- Depth at most d. A gate designates the first operand as the shifted
one, interchanging ports as necessary. Any two signs and any exact
post-division are allowed. There is no distinctness condition. -/
inductive Circuit (S : Nat) : Nat → Int → Prop
  | unit (d : Nat) : Circuit S d 1
  | zero (d : Nat) : Circuit S d 0
  | gate {d p r : Nat} {x y z : Int} (sx sy : Bool)
      (left : Circuit S d x) (right : Circuit S d y) (cap : p ≤ S)
      (eq : (2:Int)^r * z = signed sx (2^p * x) + signed sy y) :
      Circuit S (d+1) z

variable {S d t : Nat} {z : Int}

theorem Circuit.succ (c : Circuit S d z) : Circuit S (d+1) z := by
  induction c with
  | unit => exact .unit _
  | zero => exact .zero _
  | gate sx sy _ _ hp eq ihl ihr => exact .gate sx sy ihl ihr hp eq

theorem Circuit.weaken (c : Circuit S d z) (le : d ≤ t) : Circuit S t z := by
  induction le with
  | refl => exact c
  | step _ ih => exact ih.succ

/-- A stored label annotated with an upper bound on its depth. -/
structure Wire where
  v : Int
  depth : Nat

/-- Input and earlier wires available below a gate at level t. -/
def Feed (l : List Wire) (t : Nat) (x : Int) : Prop :=
  x = 0 ∨ x = 1 ∨ ∃ w ∈ l, w.depth ≤ t ∧ w.v = x

/-- Newest first. Both parents can select the same earlier label.
The gate equation permits zero, either output sign and exact division.
The natural odd normalization with absolute values is a special case. -/
inductive Net (S : Nat) : List Wire → Prop
  | nil : Net S []
  | put {l : List Wire} {d p r : Nat} {x y z : Int} (sx sy : Bool)
      (prev : Net S l) (left : Feed l d x) (right : Feed l d y) (cap : p ≤ S)
      (eq : (2:Int)^r * z = signed sx (2^p * x) + signed sy y) :
      Net S (⟨z,d+1⟩ :: l)

theorem Feed.of_previous {l : List Wire} {x : Int}
    (f : Feed l d x) (all : ∀ w ∈ l, Circuit S w.depth w.v) :
    Circuit S d x := by
  rcases f with rfl|rfl|⟨w,hw,le,rfl⟩
  · exact .zero d
  · exact .unit d
  exact (all w hw).weaken le

theorem Net.entries {l : List Wire} (valid : Net S l) :
    ∀ w ∈ l, Circuit S w.depth w.v := by
  induction valid with
  | nil => simp
  | put sx sy _ left right cap eq ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl|mem
    · exact .gate sx sy (left.of_previous ih) (right.of_previous ih) cap eq
    exact ih _ mem

theorem Net.output {l : List Wire} (valid : Net S l) (f : Feed l d z) :
    Circuit S d z :=
  f.of_previous valid.entries

theorem signed_flip (s : Bool) (x : Int) : signed (!s) x = -signed s x := by
  cases s <;> simp [signed]

/-- Put the sign produced by an absolute-value gate on its operands. -/
theorem Net.absolute {l : List Wire} {p r : Nat} {x y : Int}
    (sx sy : Bool) (prev : Net S l)
    (left : Feed l d x) (right : Feed l d y) (cap : p ≤ S)
    (eq : (2:Int)^r * z = ((signed sx (2^p*x) + signed sy y).natAbs : Int)) :
    Net S (⟨z,d+1⟩ :: l) := by
  by_cases h : 0 ≤ signed sx (2^p*x) + signed sy y
  · exact .put (r:=r) sx sy prev left right cap (by omega)
  exact .put (r:=r) (!sx) (!sy) prev left right cap (by rw [signed_flip,signed_flip];omega)

end Shift.Depth
