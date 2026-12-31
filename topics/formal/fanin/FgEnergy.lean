import FgCycle

/-! Integer form of the independent-list second moment in Section 11. -/
namespace FanIn.Sample

def row (q : Nat) (f : Nat → Int) (ys : List Nat) (x : Nat) : Int :=
  tot ys fun y => f ((x+y)%q)

def sq (q : Nat) (f : Nat → Int) : Int :=
  tot (List.range q) fun x => f x * f x

variable {q : Nat} {f : Nat → Int}

theorem sq_pos (q : Nat) (f : Nat → Int) : 0 ≤ sq q f :=
  tot_nonneg fun _ _ => sq_nonneg _

theorem row_total (q : Nat) (f : Nat → Int) (ys : List Nat) :
    tot (List.range q) (row q f ys) = (ys.length : Int) * tot (List.range q) f := by
  unfold row
  rw [swap]
  simp only [cyclic, tot_const]

theorem row_add (q : Nat) (f : Nat → Int) (ys : List Nat) (x y : Nat) :
    row q f (y::ys) x = f ((x+y)%q) + row q f ys x := by simp [row]

theorem average_step (h : tot (List.range q) f = 0) (ys : List Nat) (x : Nat) :
    tot (List.range q) (fun y => row q f (y::ys) x * row q f (y::ys) x) =
    sq q f + (q : Int) * (row q f ys x * row q f ys x) := by
  let w := row q f ys x
  let a := fun y => f ((x+y)%q)
  have h1 : tot (List.range q) a = 0 := (cyclic' q x f).trans h
  have h2 : tot (List.range q) (fun y => a y * a y) = sq q f :=
    cyclic' q x (fun t => f t * f t)
  calc
    _ = tot (List.range q) (fun y => a y * a y + a y * (2*w) + w*w) := by
      apply tot_congr
      intro y _
      rw [row_add]
      change (a y+w)*(a y+w) = _
      grind
    _ = _ := by
      rw [tot_add, tot_add, h2, tot_rmul, h1, tot_const, List.length_range]
      simp [w]

theorem sq_step (h : tot (List.range q) f = 0) (ys : List Nat) :
    tot (List.range q) (fun y => sq q (row q f (y::ys))) =
    (q : Int) * (sq q f + sq q (row q f ys)) := by
  calc
    _ = tot (List.range q) (fun x => tot (List.range q)
        (fun y => row q f (y::ys) x * row q f (y::ys) x)) := by
      unfold sq
      rw [swap]
    _ = _ := by
      simp only [average_step h, tot_add, tot_const, List.length_range, tot_lmul]
      rw [Int.mul_add]
      rfl

/-- Sum over *all* ordered lists, before division by both list lengths. -/
theorem sq_exact (h : tot (List.range q) f = 0) (n : Nat) :
    tot (samples (List.range q) n) (fun ys => sq q (row q f ys)) =
      (q : Int)^n * (n : Int) * sq q f := by
  induction n with
  | zero => simp [samples, sq, row]
  | succ n ih =>
    rw [tot_samples]
    simp only [sq_step h, tot_lmul, tot_add, ih, tot_const, samples_length,
      List.length_range, Int.natCast_pow, Int.pow_succ, Int.natCast_succ]
    grind

end FanIn.Sample
