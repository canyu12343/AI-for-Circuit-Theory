import FgProbability
namespace FanIn.Sample
noncomputable section

variable {g d W a b p q G : Nat}

/-- The positional test involving j slots depends only on that prefix. -/
theorem low_digits (G : Nat) (xs : List Pick) (j : Nat) :
    evaluate G xs % G^j = evaluate G (xs.take j) % G^j := by
  induction j generalizing xs with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.take_succ_cons,evaluate,evaluate,Nat.pow_succ']
      have h : G * evaluate G xs % (G*G^j) =
          G * evaluate G (xs.take j) % (G*G^j) := by
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ih]
      rw [Nat.add_mod, h, ← Nat.add_mod]

theorem all_prefixes (xs : List Pick) {j z u : Nat} (hq : G^j ∣ q)
    (h : evaluate G xs % q = (z+u)%q) :
    evaluate G (xs.take j) % G^j = (z+u) % G^j := by
  rw [← low_digits, ← Nat.mod_mod_of_dvd _ hq, h,Nat.mod_mod_of_dvd _ hq]

theorem mod_targets (x u : Nat) (hp : 0 < p) (hd : p ∣ q) :
    tot (List.range q) (fun z => eqmod p x (z+u)) = (↑(q/p):Int) := by
  have h1 := cyclic p u (fun a => flag (x%p=a))
  rw [hit_sum,flag_true (Nat.mod_lt _ hp)] at h1
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m hp]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,List.range_add, tot_append,ih,tot_map,Int.natCast_succ]
    congr 1
    apply Eq.trans _ h1
    apply tot_congr
    intro a ha
    unfold eqmod
    rw [Nat.add_assoc,Nat.mul_add_mod_self_left]

/-- Prefixes retained in a prescribed trial z, over all earlier list choices. -/
def retained (ss : List (Stage g d W a b)) (us : List Nat) (j z : Nat) : Int :=
  tot us fun u => tot (allRecords (ss.take j)) fun xs =>
    eqmod ((g^d)^j) (evaluate (g^d) xs) (z+u)

def optionsBefore (ss : List (Stage g d W a b)) (j : Nat) : Nat :=
  ((ss.take j).map (fun s => W*s.D)).prod

theorem retained_all (ss : List (Stage g d W a b)) (us : List Nat)
    {j : Nat} (hg : 0 < g) (hd : (g^d)^ss.length ∣ q) (hj : j ≤ ss.length) :
    tot (List.range q) (retained ss us j) =
      (us.length:Int)*((optionsBefore ss j:Int)*(↑(q/((g^d)^j)):Int)) := by
  have hp : 0 < (g^d)^j := Nat.pow_pos (Nat.pow_pos hg)
  have hd' := Nat.dvd_trans (Nat.pow_dvd_pow (g^d) hj) hd
  unfold retained
  rw [swap]
  rw [← tot_const us]
  apply tot_congr
  intro u _
  rw [swap]
  simp only [mod_targets _ _ hp hd', tot_const, all_length, optionsBefore]

theorem retained_nonneg (ss : List (Stage g d W a b)) (us : List Nat) (j z : Nat) :
    0 ≤ retained ss us j z :=
  tot_nonneg (fun _ _ => tot_nonneg fun _ _ => eqmod_nonneg _ _ _)

end
end FanIn.Sample
