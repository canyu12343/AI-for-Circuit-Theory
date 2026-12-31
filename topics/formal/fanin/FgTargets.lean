import FgBad

namespace FanIn.Sample
noncomputable section
open Classical

variable {α β : Type}

/-- A record contributes at one residue only. Lists preserve distinct records
even when their arithmetic images coincide. -/
def freq (q : Nat) (xs : List α) (code : α → Nat) (event : α → Prop)
    (x : Nat) : Int := number xs fun r => event r ∧ code r % q = x

theorem hit_sum (a n : Nat) :
    tot (List.range n) (fun x => flag (a = x)) = flag (a<n) := by
  induction n with
  | zero => simp [flag]
  | succ n ih =>
    rw [List.range_succ, tot_append, ih, tot_cons, tot_nil]
    by_cases h : a < n
    · simp [h, Nat.ne_of_lt h, show a < n+1 by omega]
    · by_cases e : a = n
      · simp [e]
      · simp [h,e,show ¬ a<n+1 by omega]

theorem freq_total {q : Nat} (hq : 0 < q) (xs : List α) (code : α → Nat)
    (event : α → Prop) :
    tot (List.range q) (freq q xs code event) = number xs event := by
  unfold freq number
  rw [swap]
  apply tot_congr
  intro y _
  simp only [flag_joint, tot_lmul, hit_sum, flag_true (Nat.mod_lt (code y) hq), Int.mul_one]

/-- The center has no divisions. The event multiplier w is its reciprocal mass. -/
def gap (q : Nat) (xs : List α) (code : α → Nat) (test : β → α → Prop) (w : β → Int)
    (e : β) (x : Nat) : Int := (q : Int) * w e * freq q xs code (test e) x - xs.length

theorem gap_centered {q : Nat} {xs : List α} {es : List β}
    {code : α → Nat} {test : β → α → Prop} {w : β → Int} (hq : 0 < q)
    (hw : ∀ e ∈ es, w e * number xs (test e) = xs.length) :
    centered q es (gap q xs code test w) := by
  intro e he
  unfold gap
  rw [tot_sub, tot_lmul, freq_total hq, Int.mul_assoc, hw e he, tot_const,
    List.length_range, Int.sub_self]

def sums : List (List Nat) → List Nat
  | [] => [0]
  | ys::zs => ys.flatMap (fun y => (sums zs).map (fun z => y+z))

theorem sum_count {n : Nat} (zs : List (List Nat)) (h : ∀ ys ∈ zs, ys.length = n) :
    (sums zs).length = n^zs.length := by
  induction zs with
  | nil => simp [sums]
  | cons ys zs ih =>
    have ht := ih (fun us hu => h us (by simp [hu]))
    have he := h ys (by simp)
    have hs : ((sums (ys::zs)).length : Int) =
        (ys.length : Int) * (sums zs).length := by
      have eq := tot_flat ys (fun y => (sums zs).map (fun z => y+z)) (fun _ => 1)
      simpa only [sums, tot_const, Int.mul_one, List.length_map] using eq
    rw [he, ht] at hs
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast hs

theorem smooth_sum {q x : Nat} (hx : x < q) (f : β → Nat → Int) (e : β)
    (zs : List (List Nat)) :
    smooth q f zs e x = tot (sums zs) (fun u => f e ((x+u)%q)) := by
  induction zs generalizing x with
  | nil => simp [smooth, sums, Nat.mod_eq_of_lt hx]
  | cons ys zs ih =>
    simp only [smooth, row, sums, tot_flat]
    apply tot_congr
    intro y _
    rw [ih (Nat.mod_lt _ (Nat.zero_lt_of_lt hx)), tot_map]
    simp only [Nat.mod_add_mod, Nat.add_assoc]

/-- Number of surviving (record, translation indices) for the given local event. -/
def hits (q : Nat) (xs : List α) (code : α → Nat) (zs : List (List Nat))
    (x : Nat) (event : α → Prop) : Int :=
  tot (sums zs) fun u => freq q xs code event ((x+u)%q)

theorem gap_smooth {q x : Nat} (hx : x < q) {xs : List α} {code : α → Nat}
    {test : β → α → Prop} {w : β → Int} (zs : List (List Nat)) (e : β) :
    smooth q (gap q xs code test w) zs e x =
      (q : Int) * w e * hits q xs code zs x (test e) -
        (sums zs).length * (xs.length : Int) := by
  rw [smooth_sum hx]
  unfold gap hits
  rw [tot_sub, tot_lmul, tot_const]

end
end FanIn.Sample
