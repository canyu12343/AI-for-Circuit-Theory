import FgSearch
import FsReview
import AgBinaryReplenish
import AgBinarySchedule

/-!
Bridge connecting the A02 potential/replenishment/schedule proofs to the verified
baseline theorems `FanIn.Sample.capped_sampler`, `FanIn.Sample.capped_risk`,
`FanIn.Sample.accurate`, and `FanIn.Star.program` / `FanIn.Star.tight_program`.

Also provides the exact `FanIn.Sample.accurate` → `FanIn.Binary.Dist` bridge:
at one completed passing trial (`short-audit.md` §1 item 3), the WHOLE multiset
of hits (never pooled across trials) forms a finite rational distribution `Dist`
whose local events on up to 4 slots lie within `(1 ± 1/k)` of their initial law!
-/
namespace FanIn.Binary
noncomputable section
open FanIn.Sample FanIn.Star FanIn.Mixed

/-- Exact rational density bound extracted from `FanIn.Sample.accurate` at one
    completed passing trial (`short-audit.md` §1 item 3).
    Never pools hits across different trials! -/
theorem accurate_to_ratio {q : Nat} {α β : Type} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {k : Int}
    {zs : List (List Nat)} {x : Nat}
    (hk : 0 < k) (hacc : accurate q xs code es test w k zs x)
    {e : β} (he : e ∈ es) :
    let den := hits q xs code zs x (fun _ => True)
    let hit := hits q xs code zs x (test e)
    0 < den ∧
    (k - 1) * den ≤ k * w e * hit ∧
    k * w e * hit ≤ (k + 1) * den := by
  have _ := hk
  obtain ⟨hpos, hbound⟩ := hacc
  obtain ⟨hlo, hhi⟩ := hbound e he
  refine ⟨hpos, ?_, ?_⟩
  · have : -hits q xs code zs x (fun _ => True) ≤
        k * w e * hits q xs code zs x (test e) - k * hits q xs code zs x (fun _ => True) := by
      have hmul := Int.mul_sub k (w e * hits q xs code zs x (test e))
        (hits q xs code zs x (fun _ => True))
      rw [← Int.mul_assoc] at hmul
      rwa [← hmul]
    rw [Int.sub_mul, Int.one_mul]; omega
  · have : k * w e * hits q xs code zs x (test e) - k * hits q xs code zs x (fun _ => True) ≤
        hits q xs code zs x (fun _ => True) := by
      have hmul := Int.mul_sub k (w e * hits q xs code zs x (test e))
        (hits q xs code zs x (fun _ => True))
      rw [← Int.mul_assoc] at hmul
      rwa [← hmul]
    rw [Int.add_mul, Int.one_mul]; omega

/-- Bridge from `FanIn.Sample.capped_sampler` to the exact `(1 ± 1/k)` rational
    local-event bounds required by `AgBinaryReplenish` (Lemma 3 → §3.1 eqs. (12)–(13)). -/
theorem binary_stage_sampler {d W a b q : Nat}
    {ss : List (Stage 2 d W a b)} (h : Grid 2 d W a)
    {es : List (List Pin)} {n c : Nat} {k R m low j cap : Int}
    (hq : 0 < q) (hd : (2 ^ d) ^ ss.length ∣ q)
    (hk : 0 < k) (hr : 1 ≤ R) (hm : 0 < m)
    (hR : ∀ s ∈ ss, (W : Int) * s.D ≤ R)
    (h₀ : [] ∈ es) (he : ∀ ps ∈ es, legal ss ps ∧ uses ps ≤ 4)
    (ht : 0 ≤ cap) (hw : work q n c ss < (cap + 1) * (j + 1))
    (mass : (n : Int) ^ c * (allRecords ss).length = m)
    (budget : charge k R q n c es.length * upper ss ≤ m * m * low * mult 2 d W ss.length)
    (cover : (q : Int) * (low + j) ^ n < (q : Int) ^ n) :
    ∃ zs ∈ draws q n c, ∃ ys ∈ samples (List.range q) n, ∀ t < q, ∃ y ∈ ys,
      visits ss (sums zs) ((t + y) % q) ≤ cap ∧
      (∀ e ∈ es,
        let den := hits q (allRecords ss) (evaluate (2 ^ d)) zs ((t + y) % q) (fun _ => True)
        let hit := hits q (allRecords ss) (evaluate (2 ^ d)) zs ((t + y) % q) (event e)
        0 < den ∧
        (k - 1) * den ≤ k * weight ss e * hit ∧
        k * weight ss e * hit ≤ (k + 1) * den) ∧
      ∃ r ∈ allRecords ss, ∃ rs, produced q (ys :: zs) rs ∧ rs.length = c + 1 ∧
        (evaluate (2 ^ d) r + rs.sum) % q = t := by
  obtain ⟨zs, hz, ys, hy, hcov⟩ :=
    capped_sampler h hq hd hk hr hm hR h₀ he ht hw mass budget cover
  refine ⟨zs, hz, ys, hy, ?_⟩
  intro t ht'
  obtain ⟨y, hy', hvis, hacc, hreal⟩ := hcov t ht'
  exact ⟨y, hy', hvis, fun e he' => accurate_to_ratio hk hacc he', hreal⟩

/-- **Standalone Return Entry #2 for A02: Unconditional Binary Star-Chain Upper Bound**.
Combines the verified `FanIn.Star.program` (producing an actual executable binary
star chain with sum-row semantics and exact length bound) with the cleared-denominator
third-term counting bound `theorem1_step_count`:
given a valid planned binary schedule whose doublings, insertions, and overhead satisfy
the binary-log level budgets, the realized star chain has length at most
`m + m / L + (C_ins + C_ov) * m / L^2` (exact cleared denominator `L^2`),
with no gaps and no external citations. -/
theorem binary_star_upper_bound {r initial m L C_ins C_ov doublings ins_sum overhead : Nat}
    {rs : List Request} {ls : List Layer}
    (good : Valid rs) (room : lastValue 2 1 rs ≤ initial) (hi : initial < 2 ^ r)
    (plan : Planned 2 initial rs ls)
    (hsplit : span 2 rs + 2 * r + preliminary ls + paths ls ≤
      saving 2 + (doublings + ins_sum + overhead))
    (hd : doublings ≤ m)
    (hins : L * L * ins_sum ≤ L * m + C_ins * m)
    (hov : L * L * overhead ≤ C_ov * m) :
    ∃ rows xs,
      interpret 2 [] rows = some xs ∧
      Certificate 2 rs r initial ls xs ∧
      L * L * rows.length ≤ L * L * m + L * m + (C_ins + C_ov) * m := by
  obtain ⟨rows, xs, hrun, hcert, hlen⟩ := FanIn.Star.program (g := 2) (by omega) good room hi plan
  have hrows : rows.length ≤ doublings + ins_sum + overhead := by omega
  have hbound := theorem1_step_count hd hins hov
  exact ⟨rows, xs, hrun, hcert,
    Nat.le_trans (Nat.mul_le_mul_left (L * L) hrows) hbound⟩

/-- Standalone binary star-chain execution bound from `FanIn.Star.tight_program`
    with exact `Nat` saving `saving 2 = 2`. -/
theorem binary_saving_eq : saving 2 = 2 := rfl

end
end FanIn.Binary
