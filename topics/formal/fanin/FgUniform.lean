import FgEvents
import FgSampler

namespace FanIn.Sample
noncomputable section

variable {g d W a b q : Nat}

def prodCost (ss : List (Stage g d W a b)) : Int :=
  (ss.map fun s =>
    ((g^d:Nat):Int)*((W:Int)*s.D)+4*s.C*((W:Int)*s.D)*((W:Int)*s.D)).prod

theorem factor_formula (h : Grid g d W a) (ss : List (Stage g d W a b)) :
    factor (ss.map (fun s => s.slot h)) = prodCost ss := by
  induction ss with
  | nil => simp [factor,prodCost]
  | cons s ss ih =>
    rw [List.map_cons, factor, slot_cost, ih]
    simp only [prodCost,List.map_cons,List.prod_cons]

def mult (g d W h : Nat) : Int :=
  ((W*W : Nat):Int)*(((g^d)^h : Nat):Int)

def upper (ss : List (Stage g d W a b)) : Int :=
  prodCost ss * (((W*W+W*W : Nat):Int)*(g^W : Nat))

theorem block_collision (h : Grid g d W a) (ss : List (Stage g d W a b))
    (hq : 0 < q) (hd : (g^d)^ss.length ∣ q) :
    mult g d W ss.length * collisions q (allRecords ss) (evaluate (g^d)) ≤ upper ss := by
  have ht := staggered_bound h.base h.width (ss.map (fun s => s.slot h)) hq (by
    rwa [List.length_map])
  rw [List.length_map, factor_formula] at ht
  rw [coll_map hq, records_map h]
  exact ht

theorem mult_pos (h : Grid g d W a) (l : Nat) : 0 < mult g d W l :=
  Int.mul_pos (Int.natCast_pos.mpr (Nat.mul_pos h.width h.width))
    (Int.natCast_pos.mpr (Nat.pow_pos (Nat.pow_pos h.base)))

def uses : List Pin → Nat
  | [] => 0
  | none::ps => uses ps
  | some _::ps => (uses ps)+1

theorem weight_bound {ss : List (Stage g d W a b)} {ps : List Pin} {R : Int}
    (h : legal ss ps) (hw : 0<W) (hr : 1 ≤ R)
    (hm : ∀ s ∈ ss, (W:Int)*s.D ≤ R) : weight ss ps ≤ R^uses ps := by
  induction ps generalizing ss with
  | nil => simp [weight,uses]
  | cons p ps ih =>
    cases ss with
    | nil => simp [legal] at h
    | cons s ss =>
      have ht : ∀ x ∈ ss, (W:Int)*x.D ≤ R := fun x hx => hm x (by simp [hx])
      cases p with
      | none => exact ih h ht
      | some r =>
        obtain ⟨u,i⟩ := r
        rw [weight, uses, Int.pow_succ, Int.mul_comm (R^uses ps)]
        exact Int.mul_le_mul (hm s (by simp)) (ih h.2.2 ht)
          (Int.le_of_lt (weight_pos h.2.2 hw)) (by omega)

theorem weight_four {ss : List (Stage g d W a b)} {ps : List Pin} {R : Int}
    (h : legal ss ps) (hw : 0<W) (hr : 1 ≤ R)
    (hm : ∀ s ∈ ss, (W:Int)*s.D ≤ R) (hp : uses ps ≤ 4) :
    0 ≤ weight ss ps ∧ weight ss ps ≤ R^4 := by
  have he := weight_bound h hw hr hm
  refine ⟨Int.le_of_lt (weight_pos h hw), Int.le_trans he ?_⟩
  have hv : 1 ≤ R^(4-uses ps) := by
    have hpos := Int.pow_pos (show 0 < R by omega) (m:=4-uses ps)
    omega
  have hh := Int.mul_le_mul_of_nonneg_left hv (Int.pow_nonneg
    (show 0 ≤ R by omega) (m := uses ps))
  rw [Int.mul_one, ← Int.pow_add, Nat.add_sub_of_le hp] at hh
  exact hh

end
end FanIn.Sample
