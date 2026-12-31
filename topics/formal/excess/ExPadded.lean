import ExOpt
import ExClear

/-!
Conditional transfer to any list of distinct odd multiples of the
modulus. None of the additional labels is a full signal. The order in
which an actual program generates them is unrestricted.
-/

namespace Excess.Pad

variable {n w z x : Nat} {b : Board n} {E : Table n} {ys : List Nat}

def Small (b : Board n) (w : Nat) := ∀ x, Ordinary b x → x < 2^w

structure Padding (w : Nat) (ys : List Nat) : Prop where
  distinct : ys.Nodup
  odd : ∀ x ∈ ys, x % 2 = 1
  divisible : ∀ x ∈ ys, modulus w ∣ x

def extend (b : Board n) (ys : List Nat) : Board n :=
  { b with targets := b.targets ++ ys }

theorem Padding.large (pad : Padding w ys) (hx : x ∈ ys) : modulus w ≤ x := by
  have := pad.odd x hx
  exact Nat.le_of_dvd (by omega) (pad.divisible x hx)

theorem extend_layout (lay : Layout b) (small : Small b w) (pad : Padding w ys) :
    Layout (extend b ys) := by
  have disjoint : ∀ x, Ordinary b x → ∀ y ∈ ys, x ≠ y := by
    intro x hx y hy
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_trans (small x hx) (modulus_big w)) (pad.large hy))
  constructor
  · exact List.nodup_append.mpr ⟨lay.distinct, pad.distinct,
      fun _ h => disjoint _ (List.mem_cons_of_mem 1 h)⟩
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact lay.paid h
    · exact disjoint _ List.mem_cons_self _ h rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact lay.odd h
    · exact pad.odd x h
  · exact fun h => List.mem_append.mpr (Or.inl (lay.requested h))
  · exact lay.location
  · exact lay.untagged
  · exact lay.terminal
  · exact lay.result

private theorem classify (small : Small b w) (pad : Padding w ys)
    (ox : Ordinary (extend b ys) x) :
    SmallOrPad w x ∧ ((Ordinary b x ∧ cut w x = x) ∨ cut w x = 0) := by
  by_cases h : Ordinary b x
  · exact ⟨Or.inl (small x h), Or.inl ⟨h, cut_small (small x h)⟩⟩
  · have extra : x ∈ ys := by
      simp only [Ordinary, extend, List.mem_cons, List.mem_append] at ox h
      grind
    exact ⟨Or.inr (pad.divisible x extra), Or.inr (cut_pad (pad.large extra))⟩

private theorem odd_ordinary (lay : Layout b) (o : Ordinary b x) : x % 2 = 1 := by
  rcases List.mem_cons.mp o with rfl | h
  · decide
  · exact lay.odd h

private theorem missing_one {s : List (Fin n)} {c : Nat}
    (lay : Layout b) (hz : b.copy z = some c) (bad : ¬ b.marked s z)
    (ox : Ordinary b x) (rx : Ready b s c x) (e : Mix z x 0) : False := by
  obtain ⟨p, _, hp, _, eq⟩ := e
  have k : (z : Rat) = p * x := by simpa [Rat.add_zero] using eq
  have same := odd_ratio (lay.odd (lay.requested hz)) (odd_ordinary lay ox) hp k
  subst x
  exact bad (rx hz)

private theorem missing_both {c : Nat}
    (lay : Layout b) (hz : b.copy z = some c) (e : Mix z 0 0) : False := by
  obtain ⟨_, _, _, _, eq⟩ := e
  have h : (z : Rat) = 0 := by simpa [Rat.add_zero] using eq
  have zero : z = 0 := by exact_mod_cast h
  have := lay.odd (lay.requested hz)
  omega

private theorem drop_last {t a : Nat} (h : Four z t a 0) : Mix z t a := by
  obtain ⟨p, q, _, hp, hq, _, eq⟩ := h
  exact ⟨p, q, hp, hq, by simpa [Rat.add_zero] using eq⟩

private theorem drop_middle {t a : Nat} (h : Four z t 0 a) : Mix z t a := by
  obtain ⟨p, _, r, hp, _, hr, eq⟩ := h
  exact ⟨p, r, hp, hr, by simpa [Rat.add_zero] using eq⟩

/-- Covers both locations of a filler in a reference substitution. If one
    ordinary word remains, the original zero-helper rule applies. If both
    disappear, a dyadic coincidence of two different signals would follow. -/
theorem extend_rules (lay : Layout b) (rules : LocalRules b) (small : Small b w)
    (pad : Padding w ys) : LocalRules (extend b ys) := by
  have sig : ∀ {z c}, b.copy z = some c → z < 2^w :=
    fun h => small _ (List.mem_cons_of_mem 1 (lay.requested h))
  constructor
  · intro s c z a f no cz bad oa of' ra rf gate
    obtain ⟨sa, ca⟩ := classify small pad oa
    obtain ⟨sf, cf⟩ := classify small pad of'
    have eq := cut_mix (.inl (sig cz)) sa sf gate
    rw [cut_small (sig cz)] at eq
    rcases ca with ⟨a0, ea⟩ | ea <;> rcases cf with ⟨f0, ef⟩ | ef
    · exact rules.zero no cz bad a0 f0 ra rf gate
    · rw [ea, ef] at eq
      exact missing_one lay cz bad a0 ra eq
    · rw [ea, ef] at eq
      exact missing_one lay cz bad f0 rf eq.flip
    · rw [ea, ef] at eq
      exact missing_both lay cz eq
  · intro s c z h f d t a no cz bad of' rf main ct oa ref away far idx
    obtain ⟨sa, ca⟩ := classify small pad oa
    obtain ⟨sf, cf⟩ := classify small pad of'
    have eq := cut_four (.inl (sig cz)) (.inl (sig ct)) sa sf
      (reference_identity main ref)
    rw [cut_small (sig cz), cut_small (sig ct)] at eq
    have ot : Ordinary b t := List.mem_cons_of_mem 1 (lay.requested ct)
    have rt : Ready b s c t := fun e =>
      False.elim (away (Option.some.inj (ct.symm.trans e)))
    have ra : Ready b s c a := fun e => False.elim (far (lay.location e))
    rcases ca with ⟨a0, ea⟩ | ea <;> rcases cf with ⟨f0, ef⟩ | ef
    · exact rules.one no cz bad f0 rf main ct a0 ref away far idx
    · rw [ea, ef] at eq
      exact rules.zero no cz bad ot a0 rt ra (drop_last eq)
    · rw [ea, ef] at eq
      exact rules.zero no cz bad ot f0 rt rf (drop_middle eq)
    · rw [ea, ef] at eq
      exact missing_one lay cz bad ot rt (drop_last eq)

/-- A no-width-limit lower bound on the extended instance. The six-word
    calculation is unchanged since PairHit uses only old full signals. -/
theorem padded_extract (cert : Certified b E) (small : Small b w) (pad : Padding w ys)
    {l : Program} (ok : Legal l) (all : Covers (extend b ys) l)
    (lim : l.length ≤ (extend b ys).targets.length + n) :
    ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧
      s.length ≤ (helpers (extend b ys) l).length ∧
      (extend b ys).targets.length + s.length ≤ l.length := by
  have rules := local_rules cert.layout cert.table cert.faces cert.separate
  exact extract_core (extend_layout cert.layout small pad) ok all
    (pair_limit (b := b) cert.layout cert.separate ok)
    (extend_rules cert.layout rules small pad) lim

end Excess.Pad
