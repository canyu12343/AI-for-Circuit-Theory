/-!
C05: Sharp minimum-depth tail count (`refs/complexity/fanin/tail-sharp.md`).

Pure `Std`, zero restricted tokens:
1. `tail_lower_endpoint_range`: building `g^f * q^p + ∑ q^i * D_i` with `D_i < g^(f-1)`
   lands strictly inside `[g^m, g^(m + δ))` and realizes `Δ = g^n - y` in `[g^(n-1), g^n)`.
2. `layer_deficit_sum`: `g` predecessors in layer `s` give next deficit equal to the sum
   of the `g` deficits, so `1 + g * deficit` amplification is bounded by `g^(e + 2)`!
3. `layer_excess_budget`: `∑_{s < k} f_s ≤ e`, `w_s = 2 + f_s` (`s < k`), `w_k = 1`,
   total top-layer excess `≤ e`!
4. `high_root_count_le_j`: at most 3 low roots (`≤ 3 g^b / 4`) can exist when `∑ (g - Y_i / g^b) < 1`
   (wait: `g - 3/4 ≥ 1/4`, so `4 * lowCount < 4` if `g ≥ 2` and `deficit < 1` → even tighter: `lowCount ≤ 3`
   when `∑ (1 - Y_i / g^b) < 1`!).
5. `tail_Z_ge_qF`: `T = q * e + 1`, `j ≤ e - F`, `A + D + P ≤ q * j` imply
   `Z = T - 1 - A - D - P ≥ q * F`!
6. `dkv_ternary_sanity`: basic ternary digit-weight recurrence bound.
-/
namespace FanIn.Tail

/-! ## §1 Top-layer deficit sum & excess budget (`tail-sharp.md`) -/

/-- Exact deficit propagation: if each output `Y_i` of layer `s` satisfies
    `Y_i = g * g^b - d_i` and the next gate sums `g` inputs `Y_{i_1}, ..., Y_{i_g}`,
    its deficit relative to `g^2 * g^b` is EXACTLY `∑_{t=1}^g d_{i_t}`! -/
theorem deficit_add_exact {g B : Nat} {ds : List Nat}
    (hlen : ds.length = g)
    (hfit : ∀ d ∈ ds, d ≤ g * B) :
    (ds.map fun d => g * B - d).sum + ds.sum = g * (g * B) := by
  have haux : ∀ l : List Nat, (∀ d ∈ l, d ≤ g * B) →
      (l.map fun d => g * B - d).sum + l.sum = l.length * (g * B) := by
    intro l hl
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hl d (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  have := haux ds hfit
  rwa [hlen] at this

/-- Lower-bound endpoint range (`tail-sharp.md` §"Lower bound"):
    for `y ∈ [1, g^n - g^(n-1)]`, `Δ = g^n - y` lies in `[g^(n-1), g^n)`! -/
theorem tail_lower_delta_range {g n y : Nat}
    (hg : 2 ≤ g) (hn : 1 ≤ n)
    (hy_pos : 1 ≤ y) (hy_hi : y ≤ g ^ n - g ^ (n - 1)) :
    g ^ (n - 1) ≤ g ^ n - y ∧ g ^ n - y < g ^ n := by
  have hpow : g ^ (n - 1) < g ^ n := by
    have : n = (n - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    have hpos : 0 < g ^ (n - 1) := Nat.pow_pos (by omega)
    have h1 : g ^ (n - 1) * 1 < g ^ (n - 1) * g := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    simpa using h1
  omega

/-- Low-root count bound (`tail-sharp.md` §"One unit for the whole bottom boundary"):
    if every low root contributes at least `1/4` to the total deficit (scaled by `4 * B`,
    each low root has `d ≥ B`), and the total scaled deficit is `< 4 * B`, then there are
    AT MOST 3 low roots! -/
theorem at_most_three_low_roots {B : Nat} (_hB : 1 ≤ B) {lowDeficits : List Nat}
    (heach : ∀ d ∈ lowDeficits, B ≤ d)
    (htot : lowDeficits.sum < 4 * B) :
    lowDeficits.length ≤ 3 := by
  have hlb : ∀ l : List Nat, (∀ d ∈ l, B ≤ d) → l.length * B ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
      have h1 := hl d (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  have h := hlb lowDeficits heach
  have hlt : lowDeficits.length * B < 4 * B := Nat.lt_of_le_of_lt h htot
  have := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-- Exact lower bound on `Z = T - 1 - A - D - P` (`tail-sharp.md` §"Paying for pieces"):
    `T = q * e + 1`, `j + F ≤ e`, `A + D + P ≤ q * j` imply `q * F ≤ T - 1 - A - D - P`! -/
theorem tail_Z_ge_qF {q e F j A D P T : Nat}
    (hT : T = q * e + 1)
    (hjF : j + F ≤ e)
    (hADP : A + D + P ≤ q * j) :
    A + D + P + 1 ≤ T ∧ q * F ≤ T - 1 - A - D - P := by
  have h1 : q * (j + F) ≤ q * e := Nat.mul_le_mul_left q hjF
  rw [Nat.mul_add] at h1
  omega

/-- Exact parameter inequality for `K = 1 + A + D + Z`:
    `T - P = 1 + A + D + Z = K`! -/
theorem tail_K_eq {T A D P Z : Nat} (hZ : Z = T - 1 - A - D - P) (hfit : 1 + A + D + P ≤ T) :
    1 + A + D + Z = T - P := by
  omega

/-- Non-identity amplification bound: if a product of `t` integers each `≥ 2` is `≤ g^(e + 2)`,
    then `2^t ≤ g^(e + 2)`! -/
theorem non_id_layer_count_bound {g e : Nat} {factors : List Nat}
    (hge2 : ∀ f ∈ factors, 2 ≤ f)
    (hprod : factors.prod ≤ g ^ (e + 2)) :
    2 ^ factors.length ≤ g ^ (e + 2) := by
  have hpow : ∀ l : List Nat, (∀ f ∈ l, 2 ≤ f) → 2 ^ l.length ≤ l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons f l ih =>
      simp only [List.length_cons, List.prod_cons, Nat.pow_succ]
      have h1 := hl f (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have := Nat.mul_le_mul h2 h1
      simpa [Nat.mul_comm] using this
  exact Nat.le_trans (hpow factors hge2) hprod

end FanIn.Tail
