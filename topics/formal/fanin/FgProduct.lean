import FgJoin
namespace FanIn.Sample
noncomputable section

structure Slot (b : Nat) (ks : List Nat) where
  terms : List Nat
  budget : Int
  nonneg : 0 ≤ budget
  test : localBound b ks terms budget

variable {b : Nat} {ks : List Nat}

def records : List (Slot b ks) → List Nat
  | [] => [0]
  | s::ss => prepend b s.terms (records ss)

def factor : List (Slot b ks) → Int
  | [] => 1
  | s::ss => stepCost b ks s.terms s.budget * factor ss

theorem factor_nonneg (ss : List (Slot b ks)) : 0 ≤ factor ss := by
  induction ss with
  | nil => simp [factor]
  | cons s ss ih =>
    rw [factor]
    apply Int.mul_nonneg _ ih
    exact Int.add_nonneg
      (Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg _))
      (Int.mul_nonneg (Int.natCast_nonneg _) s.nonneg)

theorem shifted_count (ss : List (Slot b ks)) (hb : 0 < b) {L : Int}
    (h : ∀ x y, L ≤ potential ks x y) (x y : Nat) :
    L * ((b^ss.length : Nat) : Int) * matchesAt (records ss) (b^ss.length) x y ≤
       factor ss * potential ks x y := by
  induction ss generalizing x y with
  | nil =>
    simpa [records, matchesAt, pairs, eqmod, flag, factor, Nat.mod_one] using h x y
  | cons s ss ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, records, factor]
    exact compose_step hb s.test (factor_nonneg ss) ih x y

theorem collision_of_mod {q : Nat} (hq : 0 < q)
    (ss : List (Slot b ks)) (hb : 0 < b) (div : b^ss.length ∣ q)
    {L : Int} (hl : 0 ≤ L) (h : ∀ x y, L ≤ potential ks x y) :
    L * ((b^ss.length : Nat) : Int) * collisions q (records ss) id ≤
      factor ss * potential ks 0 0 := by
  rw [coll_eq hq]
  apply Int.le_trans _ (shifted_count ss hb h 0 0)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg hl (Int.natCast_nonneg _))
  unfold matchesAt
  apply pairs_mono
  intro u _ v _
  simpa only [id, Nat.zero_add] using eqmod_mono div u v

end
end FanIn.Sample
