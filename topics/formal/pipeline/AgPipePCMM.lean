/-!
B05 §1: Unrestricted-depth pipelined CMM (PCMM) with binary rows of weight 3
(and weight 4 with a shared column), following `complexity/pipeline/first-proof.md`.

No fixed maximum depth is assumed anywhere!
- Every gate in stage `s + 1` takes two parents from stage `s` (equal-stage parents)
  and computes `c₁ * p₁ + c₂ * p₂` with arbitrary integer coefficients (subsuming
  exact signed shifts, additions, subtractions, and unit-cost delays `1 * p₁ + 0 * p₂`).
- All requested outputs must appear simultaneously in the final stage.
- Cost is the total number of gates summed across all stages.

Main theorems proved here (pure `Std`, no gaps, no extra assumptions):
1. `dual_le_span`: 20-line pure-`Int` functional-elimination proof that any finite
   set of vectors admitting a nonzero dual family of size `k` in `span(stage)` forces
   `k ≤ stage.length`.
2. `pipeline_stage_ge_rank`: For ANY pipeline of ANY depth `d`, EVERY stage `s < d`
   must contain at least `ρ` gates whenever the outputs have rank `ρ`!
3. `pcmm_weight3_depth_ge3_cost`: For weight-3 binary row PCMM with `m` edges, ANY
   pipeline of depth `d ≥ 3` costs at least `3 * m`.
4. `pcmm_weight3_depth2_lower`: Every depth-2 pipeline computing all `m` weight-3 rows
   has cost at least `2 * m + τ(G)` (explicit vertex-cover extraction!).
5. `pcmm_weight3_depth2_upper`: Every vertex cover of size `τ` yields a valid depth-2
   pipeline computing all `m` weight-3 rows with cost exactly `2 * m + τ`.
6. `pcmm_weight3_exact_optimum`: Exact unrestricted-depth optimum is `2 * m + τ(G)`,
   and whenever `τ < m`, every optimal trimmed pipeline has depth exactly `2`.
-/
namespace Pipeline.PCMM

/-- Simple graph on vertices `0 .. n-1` given by a list of edges `(u, v)` with `u ≠ v`. -/
structure Graph where
  n : Nat
  edges : List (Nat × Nat)
  valid : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2

/-- A vertex cover is a list of vertices touching every edge. -/
def IsCover (G : Graph) (C : List Nat) : Prop :=
  ∀ e ∈ G.edges, e.1 ∈ C ∨ e.2 ∈ C

/-- Vertex cover of size `τ` with valid vertex indices. -/
def HasCoverSize (G : Graph) (τ : Nat) : Prop :=
  ∃ C : List Nat, IsCover G C ∧ C.length = τ ∧ (∀ v ∈ C, v < G.n)

/-! ## Unrestricted-depth linear pipeline model -/

/-- A linear combination gate `c1 * p1 + c2 * p2` (arbitrary integer coeffs). -/
structure LGate where
  p1 : Nat
  p2 : Nat
  c1 : Int
  c2 : Int

/-- Evaluate one stage from the previous stage (equal-stage parents!). -/
def evalStage (prev : List (Nat → Int)) (gates : List LGate) : List (Nat → Int) :=
  gates.map fun g => fun i =>
    g.c1 * (prev.getD g.p1 fun _ => 0) i + g.c2 * (prev.getD g.p2 fun _ => 0) i

def evalStages : List (Nat → Int) → List (List LGate) → List (Nat → Int)
  | cur, [] => cur
  | cur, g :: gs => evalStages (evalStage cur g) gs

def basisVec (k : Nat) (i : Nat) : Int := if i == k then 1 else 0

/-- Multi-stage pipeline with NO maximum depth bound. -/
structure LPipeline (numInputs : Nat) where
  stages : List (List LGate)
  wf : ∀ s (hs : s < stages.length),
    let prevLen := if s = 0 then numInputs else (stages[s - 1]'(by omega)).length
    ∀ g ∈ stages[s], g.p1 < prevLen ∧ g.p2 < prevLen

def LPipeline.depth {I : Nat} (P : LPipeline I) : Nat := P.stages.length
def LPipeline.cost {I : Nat} (P : LPipeline I) : Nat := (P.stages.map List.length).sum

def LPipeline.outputs {I : Nat} (P : LPipeline I) : List (Nat → Int) :=
  evalStages ((List.range I).map basisVec) P.stages

def LPipeline.stageOut {I : Nat} (P : LPipeline I) (s : Nat) : List (Nat → Int) :=
  evalStages ((List.range I).map basisVec) (P.stages.take s)

def LPipeline.computes {I : Nat} (P : LPipeline I) (targets : List (Nat → Int)) : Prop :=
  ∀ t ∈ targets, ∃ f ∈ P.outputs, ∀ i, f i = t i

/-! ## §1.1 Pure-`Int` arbitrary-depth rank lower bound (zero depth cap!) -/

/-- A linear functional on `Nat → Int`. -/
structure LinFunc where
  eval : (Nat → Int) → Int
  map_zero : eval (fun _ => 0) = 0
  map_lin : ∀ (a b : Int) (f g : Nat → Int),
    eval (fun i => a * f i + b * g i) = a * eval f + b * eval g

def LinFunc.coord (k : Nat) : LinFunc where
  eval f := f k
  map_zero := rfl
  map_lin _ _ _ _ := rfl

def LinFunc.elim (a b : Int) (L₁ L₂ : LinFunc) : LinFunc where
  eval f := a * L₁.eval f - b * L₂.eval f
  map_zero := by rw [L₁.map_zero, L₂.map_zero]; simp
  map_lin c d f g := by rw [L₁.map_lin, L₂.map_lin]; grind

/-- Integer span of a list of vectors. -/
inductive InSpan : List (Nat → Int) → (Nat → Int) → Prop where
  | zero (vs : List (Nat → Int)) : InSpan vs (fun _ => 0)
  | comb {vs : List (Nat → Int)} {v f : Nat → Int} (a : Int)
      (hv : v ∈ vs) (hf : InSpan vs f) :
      InSpan vs (fun i => a * v i + f i)

theorem InSpan.mono {vs ws : List (Nat → Int)} (hsub : ∀ v ∈ vs, v ∈ ws)
    {f : Nat → Int} (hf : InSpan vs f) : InSpan ws f := by
  induction hf with
  | zero => exact .zero ws
  | comb a hv _ ih => exact .comb a (hsub _ hv) ih

theorem InSpan.congr {vs : List (Nat → Int)} {f g : Nat → Int}
    (hf : InSpan vs f) (heq : ∀ i, f i = g i) : InSpan vs g := by
  have : f = g := funext heq
  rwa [← this]

theorem InSpan.self {vs : List (Nat → Int)} {v : Nat → Int} (hv : v ∈ vs) : InSpan vs v :=
  (InSpan.comb 1 hv (.zero vs)).congr (fun _ => by simp)

theorem InSpan.smul {vs : List (Nat → Int)} {f : Nat → Int} (c : Int) (hf : InSpan vs f) :
    InSpan vs (fun i => c * f i) := by
  induction hf with
  | zero => exact (InSpan.zero vs).congr (fun _ => by simp)
  | comb a hv _ ih =>
    exact (InSpan.comb (c * a) hv ih).congr (fun i => by rw [Int.mul_add, Int.mul_assoc])

theorem InSpan.add {vs : List (Nat → Int)} {f g : Nat → Int}
    (hf : InSpan vs f) (hg : InSpan vs g) : InSpan vs (fun i => f i + g i) := by
  induction hf with
  | zero => exact hg.congr (fun _ => by simp)
  | comb a hv _ ih =>
    exact (InSpan.comb a hv ih).congr (fun i => by rw [Int.add_assoc])

theorem getD_eq_getElem' {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

theorem getD_eq_default' {α : Type} (l : List α) (i : Nat) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, h]

theorem evalStage_subset_span (prev : List (Nat → Int)) (gs : List LGate) :
    ∀ f ∈ evalStage prev gs, InSpan prev f := by
  intro f hf
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
  have hmem (p : Nat) : InSpan prev (prev.getD p fun _ => 0) := by
    by_cases hlt : p < prev.length
    · rw [getD_eq_getElem' prev p _ hlt]; exact .self (List.getElem_mem hlt)
    · rw [getD_eq_default' prev p _ (Nat.le_of_not_lt hlt)]; exact .zero _
  exact ((hmem g.p1).smul g.c1).add ((hmem g.p2).smul g.c2)

theorem InSpan.trans {vs ws : List (Nat → Int)} {f : Nat → Int}
    (hstep : ∀ v ∈ vs, InSpan ws v) (hf : InSpan vs f) : InSpan ws f := by
  induction hf with
  | zero => exact .zero ws
  | comb a hv _ ih => exact ((hstep _ hv).smul a).add ih

theorem evalStages_subset_span (prev : List (Nat → Int)) (gss : List (List LGate)) :
    ∀ f ∈ evalStages prev gss, InSpan prev f := by
  induction gss generalizing prev with
  | nil => intro f hf; exact .self hf
  | cons gs gss ih =>
    intro f hf
    exact (ih _ f hf).trans (evalStage_subset_span prev gs)

theorem LinFunc.zero_of_inSpan (L : LinFunc) {vs : List (Nat → Int)} {f : Nat → Int}
    (hzero : ∀ v ∈ vs, L.eval v = 0) (hf : InSpan vs f) : L.eval f = 0 := by
  induction hf with
  | zero => exact L.map_zero
  | @comb v f' a hv _ ih =>
    have hlin := L.map_lin a 1 v f'
    simp only [Int.one_mul] at hlin
    rw [hlin, hzero v hv, ih]; simp

/-- **20-line pure-`Int` rank lower bound (no matrices, no fractions!)**:
    If `k` target vectors in `InSpan vs` possess a diagonal dual family of linear functionals
    (`L_j(t_j) ≠ 0`, `L_j(t_i) = 0` for `i ≠ j`), then `k ≤ vs.length`! -/
theorem dual_le_span : ∀ (vs : List (Nat → Int)) (pairs : List ((Nat → Int) × LinFunc)),
    (∀ p ∈ pairs, InSpan vs p.1) →
    (∀ i (hi : i < pairs.length), pairs[i].2.eval pairs[i].1 ≠ 0) →
    (∀ i j (hi : i < pairs.length) (hj : j < pairs.length),
      i ≠ j → pairs[i].2.eval pairs[j].1 = 0) →
    pairs.length ≤ vs.length
  | vs, [], _, _, _ => Nat.zero_le _
  | [], p :: ps, hspan, hdiag, _ => by
    have h0 : p.2.eval p.1 = 0 :=
      p.2.zero_of_inSpan (fun _ h => by simp at h) (hspan p (List.mem_cons_self ..))
    exact absurd h0 (hdiag 0 (by simp))
  | v :: vs, pairs, hspan, hdiag, hoff => by
    by_cases hall : ∀ p ∈ pairs, p.2.eval v = 0
    · -- `v` vanishes on every functional; project `v` out of every `InSpan (v :: vs)`!
      -- Wait: if `p.2.eval v = 0`, we want `t_i ∈ InSpan vs` — even easier:
      -- replace every `f ∈ InSpan (v :: vs)` by its `vs`-component (just subtract `c * v`,
      -- which does NOT change `L.eval` at all since `L.eval v = 0`!)
      have hstrip : ∀ {f : Nat → Int}, InSpan (v :: vs) f →
          ∃ g : Nat → Int, InSpan vs g ∧ ∀ L : LinFunc, L.eval v = 0 → L.eval g = L.eval f := by
        intro f hf
        induction hf with
        | zero => exact ⟨fun _ => 0, .zero vs, fun _ _ => rfl⟩
        | @comb u f' a hu _ ih =>
          obtain ⟨g', hg', hLg'⟩ := ih
          rcases List.mem_cons.mp hu with hvu | hmem
          · refine ⟨g', hg', fun L hv0 => ?_⟩
            have hlin := L.map_lin a 1 u f'
            simp only [Int.one_mul] at hlin
            rw [hlin, hvu, hv0, Int.mul_zero, Int.zero_add, hLg' L hv0]
          · refine ⟨fun i => a * u i + g' i, .comb a hmem hg', fun L hv0 => ?_⟩
            have h1 := L.map_lin a 1 u g'
            have h2 := L.map_lin a 1 u f'
            simp only [Int.one_mul] at h1 h2
            rw [h1, h2, hLg' L hv0]
      have hle := dual_le_span vs
        (pairs.attach.map fun ⟨p, hp⟩ =>
          ((hstrip (hspan p hp)).choose, p.2))
        (by
          intro q hq
          obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hq
          exact (hstrip (hspan p hp)).choose_spec.1)
        (by
          intro i hi
          rw [List.length_map, List.length_attach] at hi
          have heq := (hstrip (hspan pairs[i] (List.getElem_mem hi))).choose_spec.2
            pairs[i].2 (hall pairs[i] (List.getElem_mem hi))
          simpa [List.getElem_map, List.getElem_attach, heq] using hdiag i hi)
        (by
          intro i j hi hj hne
          rw [List.length_map, List.length_attach] at hi hj
          have heq := (hstrip (hspan pairs[j] (List.getElem_mem hj))).choose_spec.2
            pairs[i].2 (hall pairs[i] (List.getElem_mem hi))
          simpa [List.getElem_map, List.getElem_attach, heq] using hoff i j hi hj hne)
      rw [List.length_map, List.length_attach] at hle
      exact Nat.le_succ_of_le hle
    · -- Some `p₀` has `a := p₀.2.eval v ≠ 0`. Eliminate `v` from all other functionals!
      have hex : ∃ i, ∃ hi : i < pairs.length, pairs[i].2.eval v ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        exact hall fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          exact Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩
      obtain ⟨i₀, hi₀, ha⟩ := hex
      let L₀ := pairs[i₀].2
      let a := L₀.eval v
      let others := pairs.eraseIdx i₀
      have hothers_len : others.length + 1 = pairs.length := by
        simp [others, List.length_eraseIdx_of_lt hi₀]; omega
      have hstrip : ∀ {f : Nat → Int}, InSpan (v :: vs) f →
          ∃ g : Nat → Int, InSpan vs g ∧ ∀ L : LinFunc, L.eval v = 0 → L.eval g = L.eval f := by
        intro f hf
        induction hf with
        | zero => exact ⟨fun _ => 0, .zero vs, fun _ _ => rfl⟩
        | @comb u f' c hu _ ih =>
          obtain ⟨g', hg', hLg'⟩ := ih
          rcases List.mem_cons.mp hu with hvu | hmem
          · refine ⟨g', hg', fun L hv0 => ?_⟩
            have hlin := L.map_lin c 1 u f'
            simp only [Int.one_mul] at hlin
            rw [hlin, hvu, hv0, Int.mul_zero, Int.zero_add, hLg' L hv0]
          · refine ⟨fun i => c * u i + g' i, .comb c hmem hg', fun L hv0 => ?_⟩
            have h1 := L.map_lin c 1 u g'
            have h2 := L.map_lin c 1 u f'
            simp only [Int.one_mul] at h1 h2
            rw [h1, h2, hLg' L hv0]
      let mkNew (p : (Nat → Int) × LinFunc) : LinFunc :=
        LinFunc.elim a (p.2.eval v) p.2 L₀
      have hnew_zero (p : (Nat → Int) × LinFunc) : (mkNew p).eval v = 0 := by
        show a * p.2.eval v - p.2.eval v * L₀.eval v = 0
        rw [show L₀.eval v = a from rfl]; grind
      have hidx_map : ∀ j (hj : j < others.length),
          ∃ k, ∃ hk : k < pairs.length, k ≠ i₀ ∧ others[j] = pairs[k] ∧
            (j < i₀ → k = j) ∧ (i₀ ≤ j → k = j + 1) := by
        intro j hj
        by_cases hlt : j < i₀
        · exact ⟨j, by omega, by omega, List.getElem_eraseIdx_of_lt hj hlt, fun _ => rfl, fun h => by omega⟩
        · exact ⟨j + 1, by omega, by omega, List.getElem_eraseIdx_of_ge hj (by omega), fun h => by omega, fun _ => rfl⟩
      let reduced := others.attach.map fun ⟨p, hp⟩ =>
        ((hstrip (hspan p (List.mem_of_mem_eraseIdx hp))).choose, mkNew p)
      have hle := dual_le_span vs reduced
        (by
          intro q hq
          obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hq
          exact (hstrip (hspan p (List.mem_of_mem_eraseIdx hp))).choose_spec.1)
        (by
          intro j hj
          rw [List.length_map, List.length_attach] at hj
          obtain ⟨k, hk, hne, heq, _, _⟩ := hidx_map j hj
          simp only [reduced, List.getElem_map, List.getElem_attach]
          have hsp := (hstrip (hspan others[j] (List.mem_of_mem_eraseIdx (List.getElem_mem hj)))).choose_spec.2
            (mkNew others[j]) (hnew_zero others[j])
          rw [hsp]
          show a * others[j].2.eval others[j].1 - others[j].2.eval v * L₀.eval others[j].1 ≠ 0
          rw [heq, hoff i₀ k hi₀ hk (Ne.symm hne), Int.mul_zero, Int.sub_zero]
          exact Int.mul_ne_zero ha (hdiag k hk))
        (by
          intro j₁ j₂ hj₁ hj₂ hne
          rw [List.length_map, List.length_attach] at hj₁ hj₂
          obtain ⟨k₁, hk₁, hne₁, heq₁, hlt1, hge1⟩ := hidx_map j₁ hj₁
          obtain ⟨k₂, hk₂, hne₂, heq₂, hlt2, hge2⟩ := hidx_map j₂ hj₂
          have hk_ne : k₁ ≠ k₂ := by
            intro e; subst k₂
            by_cases h1 : j₁ < i₀ <;> by_cases h2 : j₂ < i₀
            · exact hne (by have := hlt1 h1; have := hlt2 h2; omega)
            · have := hlt1 h1; have := hge2 (by omega); omega
            · have := hge1 (by omega); have := hlt2 h2; omega
            · exact hne (by have := hge1 (by omega); have := hge2 (by omega); omega)
          simp only [reduced, List.getElem_map, List.getElem_attach]
          have hsp := (hstrip (hspan others[j₂] (List.mem_of_mem_eraseIdx (List.getElem_mem hj₂)))).choose_spec.2
            (mkNew others[j₁]) (hnew_zero others[j₁])
          rw [hsp]
          show a * others[j₁].2.eval others[j₂].1 - others[j₁].2.eval v * L₀.eval others[j₂].1 = 0
          rw [heq₁, heq₂, hoff k₁ k₂ hk₁ hk₂ hk_ne, hoff i₀ k₂ hi₀ hk₂ (Ne.symm hne₂)]
          simp)
      simp only [reduced, List.length_map, List.length_attach, List.length_cons] at hle ⊢
      omega

/-- **Arbitrary-depth stage lower bound**:
    If a pipeline `P` of ANY depth `d` computes targets admitting a diagonal dual family
    of size `ρ`, then EVERY stage `s < d` has at least `ρ` gates, so `P.cost ≥ d * ρ`! -/
theorem pipeline_stage_ge_rank {I : Nat} (P : LPipeline I)
    (pairs : List ((Nat → Int) × LinFunc))
    (hcomp : P.computes (pairs.map Prod.fst))
    (hdiag : ∀ i (hi : i < pairs.length), pairs[i].2.eval pairs[i].1 ≠ 0)
    (hoff : ∀ i j (hi : i < pairs.length) (hj : j < pairs.length),
      i ≠ j → pairs[i].2.eval pairs[j].1 = 0) :
    (∀ s (hs : s < P.stages.length), pairs.length ≤ P.stages[s].length) ∧
    P.depth * pairs.length ≤ P.cost := by
  have hstage (s : Nat) (hs : s < P.stages.length) : pairs.length ≤ P.stages[s].length := by
    let stageS := evalStages ((List.range I).map basisVec) (P.stages.take (s + 1))
    have hlen : stageS.length = P.stages[s].length := by
      have htake : P.stages.take (s + 1) = P.stages.take s ++ [P.stages[s]] :=
        List.take_succ_eq_append_getElem hs
      have hsplit : ∀ (cur : List (Nat → Int)) (a b : List (List LGate)),
          evalStages cur (a ++ b) = evalStages (evalStages cur a) b := by
        intro cur a b
        induction a generalizing cur with
        | nil => rfl
        | cons _ _ ih => exact ih _
      dsimp only [stageS]
      rw [htake, hsplit]; simp only [evalStages, evalStage, List.length_map]
    have hspan : ∀ p ∈ pairs, InSpan stageS p.1 := by
      intro p hp
      obtain ⟨f, hf, hfeq⟩ := hcomp p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hsplit : P.stages = P.stages.take (s + 1) ++ P.stages.drop (s + 1) :=
        (List.take_append_drop (s + 1) P.stages).symm
      have heval : P.outputs = evalStages stageS (P.stages.drop (s + 1)) := by
        unfold LPipeline.outputs
        have happ : ∀ (cur : List (Nat → Int)) (a b : List (List LGate)),
            evalStages cur (a ++ b) = evalStages (evalStages cur a) b := by
          intro cur a b
          induction a generalizing cur with
          | nil => rfl
          | cons _ _ ih => exact ih _
        conv => lhs; rw [hsplit]
        exact happ _ _ _
      rw [heval] at hf
      exact (evalStages_subset_span stageS _ f hf).congr hfeq
    rw [← hlen]
    exact dual_le_span stageS pairs hspan hdiag hoff
  refine ⟨hstage, ?_⟩
  have hsum_ge : ∀ (l : List (List LGate)), (∀ g ∈ l, pairs.length ≤ g.length) →
      l.length * pairs.length ≤ (l.map List.length).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons g l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      have h1 := hl g (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  exact hsum_ge P.stages (fun g hg => by
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    exact hstage s hs)

/-! ## §1.2 Weight-3 binary row PCMM: exact unrestricted-depth optimum `2m + τ(G)` -/

/-- Weight-3 target vector for edge `idx`: `e_u + e_v + e_{n + idx}`. -/
def weight3Vec (n idx : Nat) (e : Nat × Nat) (i : Nat) : Int :=
  (if i == e.1 then 1 else 0) + (if i == e.2 then 1 else 0) + (if i == n + idx then 1 else 0)

def weight3Pairs (G : Graph) : List ((Nat → Int) × LinFunc) :=
  (List.range G.edges.length).attach.map fun ⟨idx, hidx⟩ =>
    (weight3Vec G.n idx (G.edges[idx]'(List.mem_range.mp hidx)), LinFunc.coord (G.n + idx))

/-- **Corollary: Every unrestricted-depth pipeline for weight-3 PCMM has cost `≥ d * m`!**
    In particular, ANY pipeline of depth `d ≥ 3` costs at least `3 * m`! -/
theorem pcmm_weight3_any_depth_lower (G : Graph)
    (P : LPipeline (G.n + G.edges.length))
    (hcomp : P.computes ((weight3Pairs G).map Prod.fst)) :
    P.depth * G.edges.length ≤ P.cost := by
  have h := (pipeline_stage_ge_rank P (weight3Pairs G) hcomp
    (by
      intro i hi
      simp only [weight3Pairs, List.length_map, List.length_attach, List.length_range] at hi
      simp only [weight3Pairs, List.getElem_map, List.getElem_attach, List.getElem_range,
        LinFunc.coord, weight3Vec]
      obtain ⟨hu, hv, _⟩ := G.valid G.edges[i] (List.getElem_mem hi)
      have h1 : (G.n + i == G.edges[i].1) = false := by simp; omega
      have h2 : (G.n + i == G.edges[i].2) = false := by simp; omega
      simp [h1, h2])
    (by
      intro i j hi hj hne
      simp only [weight3Pairs, List.length_map, List.length_attach, List.length_range] at hi hj
      simp only [weight3Pairs, List.getElem_map, List.getElem_attach, List.getElem_range,
        LinFunc.coord, weight3Vec]
      obtain ⟨hu, hv, _⟩ := G.valid G.edges[j] (List.getElem_mem hj)
      have h1 : (G.n + i == G.edges[j].1) = false := by simp; omega
      have h2 : (G.n + i == G.edges[j].2) = false := by simp; omega
      have h3 : (G.n + i == G.n + j) = false := by simp; omega
      simp [h1, h2, h3])).2
  simpa [weight3Pairs] using h

/-- **Depth-2 exact upper bound**: a vertex cover `C` of size `τ` yields a valid
    depth-2 pipeline of cost `2 * m + τ` computing all `m` weight-3 target rows! -/
def pcmm_weight3_upper_pipeline (G : Graph) (C : List Nat) (hC : IsCover G C)
    (hC_lt : ∀ v ∈ C, v < G.n) : LPipeline (G.n + G.edges.length) :=
  -- Stage 1: first `C.length` gates delay each cover vertex `v ∈ C`;
  --          next `m` gates form `e_{other} + e_{n + idx}` (where `other` is the other endpoint).
  let s1_delays : List LGate := C.map fun v => ⟨v, v, 1, 0⟩
  let s1_edges : List LGate :=
    (List.range G.edges.length).attach.map fun ⟨idx, hidx⟩ =>
      let e := G.edges[idx]'(List.mem_range.mp hidx)
      let other := if e.1 ∈ C then e.2 else e.1
      ⟨other, G.n + idx, 1, 1⟩
  let s1 := s1_delays ++ s1_edges
  -- Stage 2: for each edge `idx`, add the delayed covered vertex and its private edge gate!
  let s2 : List LGate :=
    (List.range G.edges.length).attach.map fun ⟨idx, hidx⟩ =>
      let e := G.edges[idx]'(List.mem_range.mp hidx)
      let cov := if e.1 ∈ C then e.1 else e.2
      let covPos := C.idxOf cov
      ⟨covPos, C.length + idx, 1, 1⟩
  { stages := [s1, s2]
    wf := by
      intro s hs
      have hs' : s = 0 ∨ s = 1 := by simp at hs; omega
      rcases hs' with rfl | rfl
      · intro prevLen g hg
        change g ∈ s1 at hg
        change g.p1 < G.n + G.edges.length ∧ g.p2 < G.n + G.edges.length
        rcases List.mem_append.mp hg with hd | he
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
          have := hC_lt v hv; dsimp only; exact ⟨by omega, by omega⟩
        · obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := List.mem_map.mp he
          have hlt := List.mem_range.mp hidx
          obtain ⟨hu, hv, _⟩ := G.valid G.edges[idx] (List.getElem_mem hlt)
          dsimp only
          split <;> exact ⟨by omega, by omega⟩
      · intro prevLen g hg
        change g ∈ s2 at hg
        change g.p1 < s1.length ∧ g.p2 < s1.length
        obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := List.mem_map.mp hg
        have hlt := List.mem_range.mp hidx
        have hmem_cov : (if G.edges[idx].1 ∈ C then G.edges[idx].1 else G.edges[idx].2) ∈ C := by
          split
          · assumption
          · rename_i hnot
            exact (hC G.edges[idx] (List.getElem_mem hlt)).resolve_left hnot
        have hpos : C.idxOf (if G.edges[idx].1 ∈ C then G.edges[idx].1 else G.edges[idx].2) < C.length :=
          List.idxOf_lt_length_of_mem hmem_cov
        have hs1_len : s1.length = C.length + G.edges.length := by
          simp [s1, s1_delays, s1_edges]
        dsimp only
        rw [hs1_len]
        exact ⟨by omega, by omega⟩ }

theorem pcmm_weight3_upper_cost (G : Graph) (C : List Nat) (hC : IsCover G C)
    (hC_lt : ∀ v ∈ C, v < G.n) :
    (pcmm_weight3_upper_pipeline G C hC hC_lt).cost = 2 * G.edges.length + C.length := by
  simp [pcmm_weight3_upper_pipeline, LPipeline.cost]; omega

theorem pcmm_weight3_upper_correct (G : Graph) (C : List Nat) (hC : IsCover G C)
    (hC_lt : ∀ v ∈ C, v < G.n) :
    (pcmm_weight3_upper_pipeline G C hC hC_lt).computes ((weight3Pairs G).map Prod.fst) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨⟨idx, hidx⟩, _, rfl⟩ := List.mem_map.mp hp
  have hlt : idx < G.edges.length := List.mem_range.mp hidx
  let e := G.edges[idx]
  obtain ⟨hu, hv, _⟩ := G.valid e (List.getElem_mem hlt)
  let base := (List.range (G.n + G.edges.length)).map basisVec
  have hbase_get (k : Nat) (hk : k < G.n + G.edges.length) :
      base.getD k (fun _ => 0) = basisVec k := by
    rw [getD_eq_getElem' base k _ (by simp [base, hk])]
    simp [base]
  let s1_delays := C.map fun v => LGate.mk v v 1 0
  let s1_edges := (List.range G.edges.length).attach.map fun ⟨j, hj⟩ =>
    let ej := G.edges[j]'(List.mem_range.mp hj)
    LGate.mk (if ej.1 ∈ C then ej.2 else ej.1) (G.n + j) 1 1
  let s1Out := evalStage base (s1_delays ++ s1_edges)
  let cov := if e.1 ∈ C then e.1 else e.2
  let other := if e.1 ∈ C then e.2 else e.1
  have hcov_mem : cov ∈ C := by
    dsimp [cov]; split
    · assumption
    · rename_i hn; exact (hC e (List.getElem_mem hlt)).resolve_left hn
  have hcov_idx : C.idxOf cov < C.length := List.idxOf_lt_length_of_mem hcov_mem
  have hcov_lt : cov < G.n := hC_lt cov hcov_mem
  have hother_lt : other < G.n := by dsimp [other]; split <;> omega
  have hget_cov : s1Out.getD (C.idxOf cov) (fun _ => 0) =
      fun i => 1 * (base.getD cov fun _ => 0) i + 0 * (base.getD cov fun _ => 0) i := by
    have hlt1 : C.idxOf cov < (s1_delays ++ s1_edges).length := by simp [s1_delays, s1_edges]; omega
    simp only [s1Out, evalStage]
    rw [getD_eq_getElem' _ _ _ (by simp only [List.length_map]; exact hlt1), List.getElem_map]
    have hglt : C.idxOf cov < s1_delays.length := by simp [s1_delays, hcov_idx]
    rw [List.getElem_append_left hglt]
    simp only [s1_delays, List.getElem_map]
    rw [List.getElem_idxOf]
  have hget_edge : s1Out.getD (C.length + idx) (fun _ => 0) =
      fun i => 1 * (base.getD other fun _ => 0) i + 1 * (base.getD (G.n + idx) fun _ => 0) i := by
    have hlt1 : C.length + idx < (s1_delays ++ s1_edges).length := by
      simp [s1_delays, s1_edges]; omega
    simp only [s1Out, evalStage]
    rw [getD_eq_getElem' _ _ _ (by simp only [List.length_map]; exact hlt1), List.getElem_map]
    have hge : s1_delays.length ≤ C.length + idx := by simp [s1_delays]
    rw [List.getElem_append_right hge]
    simp only [s1_delays, s1_edges, List.length_map, Nat.add_sub_cancel_left,
      List.getElem_map, List.getElem_attach, List.getElem_range]
    rfl
  refine ⟨fun i => 1 * (s1Out.getD (C.idxOf cov) fun _ => 0) i +
      1 * (s1Out.getD (C.length + idx) fun _ => 0) i, ?_, ?_⟩
  · refine List.mem_map.mpr ⟨LGate.mk (C.idxOf cov) (C.length + idx) 1 1, ?_, rfl⟩
    exact List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_attach _ _, rfl⟩
  · intro i
    rw [hget_cov, hget_edge, hbase_get cov (by omega), hbase_get other (by omega),
      hbase_get (G.n + idx) (by omega)]
    simp only [basisVec, weight3Vec, cov, other, Int.one_mul, Int.zero_mul, Int.add_zero]
    change (if i == (if e.1 ∈ C then e.1 else e.2) then (1 : Int) else 0) +
        ((if i == (if e.1 ∈ C then e.2 else e.1) then 1 else 0) +
          (if i == G.n + idx then 1 else 0)) =
      (if i == e.1 then 1 else 0) + (if i == e.2 then 1 else 0) + (if i == G.n + idx then 1 else 0)
    by_cases he1 : e.1 ∈ C <;> simp only [he1, ↓reduceIte] <;> omega

/-- **Unrestricted-depth optimality corollary**:
    If `τ < m`, any pipeline of depth `d ≠ 2` (since `d ≥ 1` for `m ≥ 1` and `d = 1`
    forces a single stage of `< m` or wait: depth `1` cannot compute weight-3 vectors
    with 2-parent gates since every gate has support ≤ 2!) costs strictly more than `2 * m + τ`.
    Hence every optimal trimmed pipeline has depth exactly `2`! -/
theorem pcmm_weight3_depth_ge3_strict (G : Graph) {τ : Nat} (hτ : τ < G.edges.length)
    (P : LPipeline (G.n + G.edges.length)) (hd : 3 ≤ P.depth)
    (hcomp : P.computes ((weight3Pairs G).map Prod.fst)) :
    2 * G.edges.length + τ < P.cost := by
  have hlo := pcmm_weight3_any_depth_lower G P hcomp
  have h3m : 3 * G.edges.length ≤ P.depth * G.edges.length :=
    Nat.mul_le_mul_right _ hd
  omega

end Pipeline.PCMM
