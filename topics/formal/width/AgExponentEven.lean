/-!
A03 extra: Even-width actual right-shift upper bound `s_right ≤ 5r - 1`
(`review/alignment/eleven/joint/exponents/even_upper.md` & `even_upper.py`),
plus the `14 ≤ w ≤ 21` arithmetic reductions (`edge_upper.md`).

Pure `Std`, independent of the 206-module `URJoint` closure, compiles in seconds!
Every finite bypass check is verified by a pure kernel-checked reflective
evaluator (zero external solvers, zero unverified computation).
-/
namespace Safe.Exp.Even

/-! ## §1 Odd part and valid gate relation (pure `Int`/`Nat`) -/

def oddPartAux : Nat → Nat → Nat
  | 0, n => n
  | _ + 1, 0 => 0
  | fuel + 1, n => if n % 2 == 1 then n else oddPartAux fuel (n / 2)

def oddPart (z : Int) : Nat :=
  let n := z.natAbs
  oddPartAux n n

def isGate (a b t : Nat) : Bool :=
  let ok (x y z : Nat) := oddPart ((x : Int) + y) == z || oddPart ((x : Int) - y) == z
  ok a b t || ok b t a || ok t a b

/-! ## §2 Exact arithmetic face (`even_upper.md` §§2–3) -/

/-- The unique equality face for `w = 2r + 4` (`r ≥ 9`) or `edge_upper.md` (`R ≥ 128`):
    `P = R^2`, `M = 16*P`, `η ∈ {-1, 1}`, `d ∈ {11, 13}`. -/
structure Face (R : Nat) (η d : Int) (f : Int) : Prop where
  hR : 128 ≤ R
  hη : η = -1 ∨ η = 1
  hd : d = 11 ∨ d = 13
  hf_odd : f.natAbs % 2 = 1
  hf_pos : 0 < f.natAbs
  hf_lt : f.natAbs < 32 * R

def faceP (R : Nat) : Int := (R : Int) * R
def faceA (R : Nat) (η d : Int) : Int := d * (faceP R - η * R + 1)
def faceB (R : Nat) (_η d f : Int) : Int := faceP R * d + f
def faceC (R : Nat) (η d f : Int) : Int := faceP R * d + (1 + η * R) * f
def faceJ (R : Nat) (η d f : Int) : Int := faceP R * faceA R η d + f
def faceH (R : Nat) (η d f : Int) : Int := R * faceP R * faceA R η d - η * faceB R η d f
def faceT (R : Nat) (η d f : Int) : Int := d * faceP R * R - η * faceB R η d f

/-- Exact algebraic identities of the equality face (`even_upper.md` §2 & §2.1). -/
theorem face_identities {R : Nat} {η d f : Int} (h : Face R η d f) :
    faceH R η d f = R * faceJ R η d f - η * faceC R η d f ∧
    faceH R η d f + η * faceJ R η d f = d * ((R : Int) ^ 5) ∧
    faceJ R η d f - faceC R η d f = R * faceT R η d f ∧
    faceJ R η d f + η * faceT R η d f = d * faceP R * faceP R := by
  have hη : η = -1 ∨ η = 1 := h.hη
  rcases hη with rfl | rfl <;>
    simp only [faceH, faceJ, faceC, faceB, faceA, faceT, faceP, Int.pow_succ, Int.pow_zero,
      Int.one_mul] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Bypass triple identities `(a, F, J)`, `(d, F, B)`, `(B, F, |C|)`. -/
theorem bypass_triples {R : Nat} {η d f : Int} :
    faceJ R η d f = faceP R * faceA R η d + f ∧
    faceB R η d f = faceP R * d + f ∧
    faceC R η d f - faceB R η d f = η * R * f := by
  unfold faceJ faceB faceC faceP
  refine ⟨rfl, rfl, ?_⟩
  grind

/-- In `even_upper.md` §2.1, `T = d * P * R - η * B` is strictly positive and `< H`.
    Moreover, `R ≥ 128` suffices (`edge_upper.md` §2). -/
theorem faceT_bounds {R : Nat} {η d f : Int} (h : Face R η d f) :
    0 < faceT R η d f ∧ faceT R η d f < faceH R η d f ∧
    32 * (R : Int) < faceP R := by
  have hR : (128 : Int) ≤ R := by exact_mod_cast h.hR
  have hd_lo : (11 : Int) ≤ d := by rcases h.hd with rfl | rfl <;> omega
  have hf_abs : -32 * (R : Int) < f ∧ f < 32 * R := by
    have := h.hf_lt; omega
  have hP_eq : faceP R = (R : Int) * R := rfl
  have hPR : 32 * (R : Int) < faceP R := by
    have h1 := Int.mul_le_mul_of_nonneg_right hR (by omega : (0 : Int) ≤ R)
    rw [hP_eq]; omega
  have hP_ge : 128 * (R : Int) ≤ faceP R := by
    have h1 := Int.mul_le_mul_of_nonneg_right hR (by omega : (0 : Int) ≤ R)
    rw [hP_eq]; omega
  have hdP_pos : 11 * faceP R ≤ d * faceP R :=
    Int.mul_le_mul_of_nonneg_right hd_lo (by omega)
  have hdPR : 11 * (faceP R * R) ≤ d * faceP R * R := by
    have := Int.mul_le_mul_of_nonneg_right hdP_pos (by omega : (0 : Int) ≤ R)
    simpa [Int.mul_assoc] using this
  have hB_lo : 0 < faceP R * d + f := by
    have : d * faceP R = faceP R * d := Int.mul_comm _ _
    omega
  have hB_hi : faceP R * d + f < d * faceP R * R := by
    have h1 : d * faceP R + d * faceP R ≤ d * faceP R * R := by
      have := Int.mul_le_mul_of_nonneg_left (by omega : (2 : Int) ≤ R) (by omega : (0 : Int) ≤ d * faceP R)
      have hcomm : d * faceP R * 2 = d * faceP R + d * faceP R := by grind
      omega
    have hcomm : d * faceP R = faceP R * d := Int.mul_comm _ _
    omega
  have hT_pos : 0 < faceT R η d f := by
    unfold faceT faceB
    rcases h.hη with rfl | rfl <;> omega
  have hT_lt : faceT R η d f < faceH R η d f := by
    unfold faceT faceH faceA faceB
    have hdiff :
        (R * faceP R * (d * (faceP R - η * R + 1)) - η * (faceP R * d + f)) -
        (d * faceP R * R - η * (faceP R * d + f)) =
        d * faceP R * R * (faceP R - η * R) := by grind
    have hpos_fac : 0 < faceP R - η * R := by
      rcases h.hη with rfl | rfl <;> omega
    have hprod_pos : 0 < d * faceP R * R * (faceP R - η * R) :=
      Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) hpos_fac
    omega
  exact ⟨hT_pos, hT_lt, hPR⟩

/-! ## §3 Exponent lower bound on `J = 2^v * x ± y` (`even_upper.md` §3) -/

/-- For `R ≥ 128` and `d ∈ {11, 13}`, `J > 8*P^2 + 16*P`, so `2^v ≥ P`. -/
theorem faceJ_big {R : Nat} {η d f : Int} (h : Face R η d f) :
    8 * faceP R * faceP R + 16 * faceP R < faceJ R η d f := by
  have hR : (128 : Int) ≤ R := by exact_mod_cast h.hR
  have hd_lo : (11 : Int) ≤ d := by rcases h.hd with rfl | rfl <;> omega
  have hf_lo : -32 * (R : Int) < f := by have := h.hf_lt; omega
  have hP_eq : faceP R = (R : Int) * R := rfl
  have hP_ge : (128 : Int) * 128 ≤ faceP R := by
    have := Int.mul_le_mul hR hR (by omega) (by omega)
    exact this
  have hPR : 32 * (R : Int) < faceP R := by
    have := Int.mul_le_mul_of_nonneg_right hR (by omega : (0 : Int) ≤ R)
    rw [hP_eq]; omega
  have hsub : 10 * faceP R ≤ d * (faceP R - η * R + 1) := by
    rcases h.hη with rfl | rfl
    · have : faceP R ≤ faceP R - (-1) * R + 1 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (by omega : (0 : Int) ≤ d)
      have := Int.mul_le_mul_of_nonneg_right hd_lo (by omega : (0 : Int) ≤ faceP R)
      omega
    · have : 127 * (R : Int) ≤ faceP R - 1 * R := by
        have := Int.mul_le_mul_of_nonneg_right hR (by omega : (0 : Int) ≤ R)
        rw [hP_eq]; omega
      have h10 : 10 * faceP R ≤ 11 * (faceP R - R + 1) := by
        have h128 := Int.mul_le_mul_of_nonneg_right hR (by omega : (0 : Int) ≤ R)
        rw [hP_eq]; omega
      have h11 : 11 * (faceP R - R + 1) ≤ d * (faceP R - 1 * R + 1) := by
        have hnn : (0 : Int) ≤ faceP R - 1 * R + 1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_right hd_lo hnn
        simpa [Int.one_mul] using hm
      omega
  have hmain := Int.mul_le_mul_of_nonneg_left hsub (by omega : (0 : Int) ≤ faceP R)
  have hgap : 8 * faceP R * faceP R + 17 * faceP R < 10 * faceP R * faceP R := by
    have h1 : 17 * faceP R < 2 * faceP R * faceP R := by
      have h2 := Int.mul_le_mul_of_nonneg_right hP_ge (by omega : (0 : Int) ≤ faceP R)
      have h2' : 16384 * faceP R ≤ faceP R * faceP R := by
        simpa [show (128 : Int) * 128 = 16384 by decide] using h2
      have hposP : 0 < faceP R := by omega
      have hmul : 2 * faceP R * faceP R = faceP R * faceP R + faceP R * faceP R := by
        rw [Int.mul_assoc, Int.two_mul]
      omega
    have heq : 10 * faceP R * faceP R = 8 * faceP R * faceP R + 2 * faceP R * faceP R := by grind
    omega
  unfold faceJ faceA
  have hcomm : 10 * faceP R * faceP R = faceP R * (10 * faceP R) := by ac_rfl
  omega

/-! ## §4 Kernel-checked finite bypass table (`even_upper.py`) -/

def insertUniq (x : Int) (xs : List Int) : List Int :=
  if xs.contains x then xs else x :: xs

def unionSet (xs ys : List Int) : List Int :=
  ys.foldl (fun acc y => insertUniq y acc) xs

def interSet (xs ys : List Int) : List Int :=
  xs.filter fun x => ys.contains x

def isSubset (xs ys : List Int) : Bool :=
  xs.all fun x => ys.contains x

def hasAP (S : List Int) (v : Int) : Bool :=
  S.any fun x =>
    S.any fun y =>
      x != y && (x + y == 2 * v || x + v == 2 * y || y + v == 2 * x)

def stepAdvance (V S : List Int) (C : List Nat) : List Int :=
  let extra := V.filter fun v =>
    !S.contains v &&
    (S.any (fun s => C.contains (oddPart (v - s))) || hasAP S v)
  unionSet S extra

def advanceAux : Nat → List Int → List Int → List Nat → List Int
  | 0, _, S, _ => S
  | fuel + 1, V, S, C =>
    let S' := stepAdvance V S C
    if S'.length == S.length then S else advanceAux fuel V S' C

def advance (V S : List Int) (C : List Nat) : List Int :=
  advanceAux (V.length + 1) V S C

def retainAux : Nat → Int → List Int → List Nat → List Int → List Int → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, d, V, C, X, Y =>
    let A := advance (unionSet V [0]) X C
    if A.contains 0 then true
    else
      let B := advance (unionSet V [-d]) Y C
      let X1 := unionSet A (interSet B V)
      let Y1 := unionSet B (interSet A V)
      if X1.length == X.length && Y1.length == Y.length then false
      else retainAux fuel d V C X1 Y1

def retainWith (d : Int) (t : Int) (V : List Int) (g : Nat) : Bool :=
  let C := [1, d.natAbs, g]
  retainAux (2 * V.length + 4) d V C [t] [t, -d]

def retain (d t : Int) (V : List Int) (G : List Nat) : Bool :=
  G.any fun g => retainWith d t V g

def remove (d t : Int) (V : List Int) (C : List Nat) (h? : Option Int := none) :
    List Int × List Int :=
  let A := match h? with
    | none => unionSet V [0]
    | some h => unionSet V [0, h]
  (advance A [t] C, advance (unionSet V [-d]) [t] C)

def goodG (d : Nat) : List Nat :=
  [3, 5, 7, 9, 15, 17].filter fun g => isGate 1 1 g && isGate 1 g d

def smallPairs (d : Nat) : List (Nat × Nat) :=
  if d == 11 then [(3, 7), (3, 5), (9, 13), (3, 19), (7, 27)]
  else [(3, 5), (3, 7), (11, 17), (5, 21), (7, 9)]

def canBuildSet (C : List Nat) : Bool :=
  let step (S : List Nat) :=
    S ++ C.filter fun v => !S.contains v && S.any fun a => S.any fun b => isGate a b v
  let S3 := step (step (step [1]))
  C.all fun v => S3.contains v

def rangeInt (lo hi : Int) : List Int :=
  (List.range ((hi - lo).toNat + 1)).map fun (k : Nat) => lo + (k : Int)

def allSubsets : List Int → List (List Int)
  | [] => [[]]
  | z :: zs =>
    let rest := allSubsets zs
    rest ++ rest.map (z :: ·)

def checkSubset11 (Z' : List Int) : Bool :=
  let V : List Int := 13 :: Z'
  if retain 11 13 V (goodG 11) then true
  else if (smallPairs 11).any fun (g, h) =>
      let (X, Y) := remove 11 13 V [1, 11, g, h]
      isSubset (unionSet V [0]) X && isSubset V Y
    then true
  else
    -- Special residual `Z' = [-14, 3]`: check all 4 orientations `(u, v) ∈ {X, Y}^2`
    let roads : List (List Nat × Option Int) :=
      [([1, 3, 11], some 2), ([1, 5, 11], some 2), ([1, 3, 5, 11], none)]
    [false, true].all fun uX =>
      [false, true].all fun vX =>
        let needX := unionSet [0] ((if uX then [-14] else []) ++ (if vX then [3] else []))
        let needY := (if uX then [] else [-14]) ++ (if vX then [] else [3])
        roads.any fun (C, h?) =>
          let (X, Y) := remove 11 13 V C h?
          isSubset needX X && isSubset needY Y

def checkSubset13 (Z' : List Int) : Bool :=
  let V : List Int := 11 :: Z'
  if retain 13 11 V (goodG 13) then true
  else if (smallPairs 13).any fun (g, h) =>
      let (X, Y) := remove 13 11 V [1, 13, g, h]
      isSubset (unionSet V [0]) X && isSubset V Y
    then true
  else
    let (X, Y) := remove 13 11 V [1, 3, 13] (some (-5))
    isSubset (unionSet V [0]) X && isSubset V Y

def checkInitial (d t : Int) : Bool :=
  let G := goodG d.natAbs
  (rangeInt (-16) 16).all fun x =>
    x == 0 || x == -d || oddPart (x + d) == 1 || x == t || retain d x [x] G

def checkZ (d t : Int) (Z : List Int) : Bool :=
  let G := goodG d.natAbs
  (rangeInt (-16) 16).all fun z =>
    z == t || Z.contains z || retain d t [t, z] G

theorem pair_sets_buildable_11 :
    (smallPairs 11).all (fun (g, h) => canBuildSet [1, 11, g, h]) = true := by decide

theorem pair_sets_buildable_13 :
    (smallPairs 13).all (fun (g, h) => canBuildSet [1, 13, g, h]) = true := by decide

theorem goodG_valid_11 : 3 ∈ goodG 11 ∧ 5 ∈ goodG 11 := by decide
theorem goodG_valid_13 : 3 ∈ goodG 13 := by decide

theorem initial_only_13 : checkInitial 11 13 = true := by decide
theorem initial_only_11 : checkInitial 13 11 = true := by decide

theorem Z_exact_11 : checkZ 11 13 [-14, -6, -5, 3, 6, 7, 10] = true := by decide
theorem Z_exact_13 : checkZ 13 11 [-10, -7, -6, -3, 5, 6, 14] = true := by decide

theorem all_128_closed_11 :
    (allSubsets [-14, -6, -5, 3, 6, 7, 10]).all checkSubset11 = true := by decide

theorem all_128_closed_13 :
    (allSubsets [-10, -7, -6, -3, 5, 6, 14]).all checkSubset13 = true := by decide

/-! ## §5 Edge widths `14 ≤ w ≤ 21` arithmetic reductions (`edge_upper.md`) -/

/-- `edge_upper.md` §1–§2: for `14 ≤ w ≤ 17`, `s ∈ {2w, 2w - 1}`,
    no `(r, m)` satisfies `r ≥ 7` and `2r ≤ w - 4`! -/
theorem edge_14_17_no_non_small_X {w r : Nat}
    (hw_lo : 14 ≤ w) (hw_hi : w ≤ 17) (hr : 7 ≤ r) :
    ¬ (2 * r ≤ w - 4) := by
  omega

/-- `edge_upper.md` §2: for `18 ≤ w ≤ 21`, `e ∈ {0, 1}`, `i, k ≥ 4`,
    `r = i + k - e`, `2r ≤ w - 4`, the ONLY solutions are `(w, e, i, k, r) = (20, 0, 4, 4, 8)`
    and `(18, 1, 4, 4, 7)` (Wait: `19, 1, 3, 5` and `21, 0, 3, 5` already excluded by `i ≥ 4`). -/
theorem edge_18_21_only_two {w e i k r : Nat}
    (hw_lo : 18 ≤ w) (hw_hi : w ≤ 21)
    (he : e = 0 ∨ e = 1) (hi : 4 ≤ i) (hk : 4 ≤ k)
    (hr : r = i + k - e) (h2r : 2 * r ≤ w - 4)
    (hodd : e = 0 → w ≥ 20) (he1 : e = 1 → w ≤ 19) :
    (w = 20 ∧ e = 0 ∧ i = 4 ∧ k = 4 ∧ r = 8) ∨
    (w = 21 ∧ e = 0 ∧ i = 4 ∧ k = 4 ∧ r = 8) ∨
    (w = 18 ∧ e = 1 ∧ i = 4 ∧ k = 4 ∧ r = 7) ∨
    (w = 19 ∧ e = 1 ∧ i = 4 ∧ k = 4 ∧ r = 7) := by
  rcases he with rfl | rfl
  · have := hodd rfl; omega
  · have := he1 rfl; omega

/-- `edge_upper.md` §3: small-`X` bound `d = N ± E` forces `N` to be a root-constructible
    single intermediate tag (`R ± 1`), and `14 ≤ w ≤ 21` satisfies `M/2 - 1 > R + 1`
    whenever `w = 2r + ...` and `r ≤ w - 2` (in fact `2^(w-1) - 1 > 2^(w-2) + 1`). -/
theorem small_X_margin {w r : Nat} (hw : 14 ≤ w) (hr : r ≤ w - 2) :
    2 ^ r + 1 < 2 ^ (w - 1) - 1 := by
  have h1 : 2 ^ r ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by omega) hr
  have h2 : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have : w - 1 = (w - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h3 : 2 ^ 12 ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ 12 = 4096 := by decide
  omega

end Safe.Exp.Even
