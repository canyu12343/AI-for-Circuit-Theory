import FgEnergy

namespace FanIn.Sample
variable {α : Type}

def centered (q : Nat) (es : List α) (f : α → Nat → Int) : Prop :=
  ∀ e ∈ es, tot (List.range q) (f e) = 0

def energy (q : Nat) (es : List α) (f : α → Nat → Int) : Int :=
  tot es fun e => sq q (f e)

/-- Unnormalized repeated averaging. -/
def smooth (q : Nat) (f : α → Nat → Int) : List (List Nat) → α → Nat → Int
  | [] => f
  | ys :: zs => fun e => row q (smooth q f zs e) ys

def draws (q n c : Nat) := samples (samples (List.range q) n) c

@[simp] theorem draws_length (q n c : Nat) :
    (draws q n c).length = (q^n)^c := by simp [draws]

theorem valid_draw {q n c : Nat} {zs : List (List Nat)}
    (hz : zs ∈ draws q n c) :
    zs.length = c ∧ ∀ ys ∈ zs, ys.length = n ∧ ∀ y ∈ ys, y < q := by
  have ⟨hl,hv⟩ := samples_mem hz
  refine ⟨hl, ?_⟩
  intro ys hy
  obtain ⟨ha,hb⟩ := samples_mem (hv ys hy)
  exact ⟨ha, fun y h => List.mem_range.mp (hb y h)⟩

variable {q : Nat} {es : List α} {f : α → Nat → Int}

theorem energy_pos (q : Nat) (es : List α) (f : α → Nat → Int) :
    0 ≤ energy q es f := tot_nonneg fun _ _ => sq_pos _ _

theorem centered_smooth (h : centered q es f) (zs : List (List Nat)) :
    centered q es (smooth q f zs) := by
  induction zs with
  | nil => exact h
  | cons ys zs ih =>
    intro e he
    rw [smooth, row_total, ih e he, Int.mul_zero]

theorem family_step (h : centered q es f) (n : Nat) :
    tot (samples (List.range q) n) (fun ys =>
      energy q es (fun e => row q (f e) ys)) =
      (q : Int)^n * n * energy q es f := by
  unfold energy
  rw [swap, ← tot_lmul]
  apply tot_congr
  intro e he
  exact sq_exact (h e he) n

/-- Formula (22) for any finite family of centered discrepancies, iterated c times. -/
theorem smooth_energy (h : centered q es f) (n c : Nat) :
    tot (draws q n c) (fun zs => energy q es (smooth q f zs)) =
      ((q : Int)^n)^c * (n : Int)^c * energy q es f := by
  unfold draws
  induction c with
  | zero => simp [samples, smooth]
  | succ c ih =>
    rw [tot_samples]
    have he (zs : List (List Nat)) :
        tot (samples (List.range q) n) (fun ys => energy q es (smooth q f (ys::zs))) =
          (q : Int)^n * n * energy q es (smooth q f zs) :=
      family_step (centered_smooth h zs) n
    simp only [he, tot_lmul, ih, Int.pow_succ]
    grind

end FanIn.Sample
