import SdVolume

/-! Explicit exceptional sets for all integer coefficients in a binary
window. The set need not be computed to use its cardinality bound. -/

namespace Shift.Depth

def joinLow (H : Nat) (highs : List Int) : List Int :=
  highs.flatMap (fun q => (List.range (2^H)).map (fun (r : Nat) => q*2^H + (r:Int)))

theorem joinLow_length (H : Nat) (highs : List Int) :
    (joinLow H highs).length = highs.length * 2^H := by
  induction highs with
  | nil => simp [joinLow]
  | cons i highs ih =>
    unfold joinLow at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

variable {h H n S d j w : Nat} {x : Int}

theorem quotient_mod (pos : 0 ≤ x) (small : x < 2^(h+H)) :
    (x/2^H)%2^h = x/2^H := by
  have hq := Int.ediv_nonneg pos (Int.le_of_lt (p2pos H))
  rw [Int.pow_add] at small
  exact Int.emod_eq_of_lt hq ((Int.ediv_lt_iff_lt_mul (p2pos H)).mpr small)

theorem joinLow_mem {highs : List Int} (q : x/2^H ∈ highs) : x ∈ joinLow H highs := by
  let z := x%2^H
  have za : 0 ≤ z := Int.emod_nonneg _ (Int.ne_of_gt (p2pos H))
  have zb : z < 2^H := Int.emod_lt_of_pos _ (p2pos H)
  have rb : z.toNat < 2^H := by
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg za,Int.natCast_pow]
    exact zb
  refine List.mem_flatMap.mpr ⟨_,q,List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr rb,?_⟩⟩
  rw [Int.toNat_of_nonneg za]
  exact Int.ediv_mul_add_emod _ _

theorem Circuit.population (c : Circuit S d x) (cut : Cut S d j H)
    (hp : 0 < h) (pos : 0 ≤ x) (small : x < 2^(h+H)) (allowed : tail d j ≤ n) :
    x ∈ joinLow H (Shift.Depth.cover h (n+1)) := by
  have q := c.member cut hp allowed
  rw [quotient_mod pos small] at q
  exact joinLow_mem q

/-- Finite version with an arbitrary cutoff satisfying a path cap. -/
theorem finite_window (cut : Cut S d j H) (big : 100 ≤ h)
    (few : 4 * tail d j ≤ h) :
    ∃ xs : List Int, xs.length ≤ 2^(h+H-h/32) ∧
      ∀ x : Int, 0 ≤ x → x < 2^(h+H) → Circuit S d x → x ∈ xs := by
  refine ⟨joinLow H (cover h (tail d j+1)),?_,?_⟩
  · rw [joinLow_length,show h+H-h/32=(h-h/32)+H by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (ways_small big (by omega))
  intro x pos small c
  exact c.population cut (by omega) pos small (Nat.le_refl _)

/-- If the high-prefix requirement fails even after two extra depth
levels, all outputs at the given or any lower depth fit one small list.
The claim also applies to the specifically odd, w-bit subpopulation. -/
theorem exceptional_window (hj : j*S < w) (hd : j = 0 ∨ 2*d ≤ S)
    (hw : 200 ≤ min w S) (bad : tail (d+2) j < w-j*S) :
    ∃ xs : List Int, xs.length ≤ 2^(w - min w S / 64) ∧
      ∀ x : Int, 0 ≤ x → x < 2^w → ∀ t ≤ d, Circuit S t x → x ∈ xs := by
  let h := height w S j
  have hlo : 100 ≤ h := by unfold h height; omega
  have hhi : h ≤ w := height_le _ _ _
  have div : min w S / 64 ≤ h / 32 := by unfold h height;omega
  have few : 4 * tail d j ≤ h := by
    have u := tail_double d j
    have v : 2 * tail (d+1) j ≤ tail (d+2) j := tail_double (d+1) j
    unfold h height
    omega
  obtain ⟨xs,sz,all⟩ := finite_window (turn_cut d j hj hd) hlo few
  have sum : h + (w-h) = w := by omega
  rw [sum] at sz all
  refine ⟨xs,Nat.le_trans sz (Nat.pow_le_pow_right (n:=2) (by decide) (by omega)),?_⟩
  intro x pos small t le c
  exact all x pos small (c.weaken le)

end Shift.Depth
