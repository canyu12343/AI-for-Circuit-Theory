import ExSelect

/-!
Extraction from a program. Only the two strictly local steps in LocalRules
and the per-pair test enter the proof. The later modules derive these from
a graph condition and arithmetic conditions on a constant number of words.
-/

namespace Excess

variable {n : Nat} {b : Board n} {l : Program} {s : List (Fin n)} {c : Nat}

structure LocalRules (b : Board n) : Prop where
  zero : ∀ {s c z a f}, ¬ b.accepts s → b.copy z = some c → ¬ b.marked s z →
    Ordinary b a → Ordinary b f → Ready b s c a → Ready b s c f →
    Mix z a f → False
  one : ∀ {s c z h f d t a}, ¬ b.accepts s → b.copy z = some c → ¬ b.marked s z →
    Ordinary b f → Ready b s c f → Mix z h f →
    b.copy t = some d → Ordinary b a → Mix t h a →
    d ≠ c → b.touch a ≠ some c → Allowed s (b.index a) → False

structure Missing (b : Board n) (l : Program) (s : List (Fin n)) (c z a f : Nat) :
    Prop where
  output : b.copy z = some c
  absent : ¬ b.marked s z
  step : Fired l z a f
  left : a ∈ 1 :: labels l
  right : f ∈ 1 :: labels l
  leftOK : Ready b s c a
  rightOK : Ready b s c f

theorem Missing.flip {z a f : Nat} (m : Missing b l s c z a f) :
    Missing b l s c z f a :=
  ⟨m.output, m.absent, m.step.flip, m.right, m.left, m.rightOK, m.leftOK⟩

private theorem earlier {x : Nat} {g : Gate} (h : x ∈ 1 :: labels l) :
    x ∈ 1 :: labels (g :: l) := by
  simp only [labels_cons, List.mem_cons] at h ⊢
  exact h.imp_right Or.inr

private theorem Missing.keep {z a f : Nat} {g : Gate} (m : Missing b l s c z a f) :
    Missing b (g :: l) s c z a f :=
  ⟨m.output, m.absent,
    m.step.imp (List.mem_cons_of_mem g) (List.mem_cons_of_mem g),
    earlier m.left, earlier m.right, m.leftOK, m.rightOK⟩

/-- Chronological induction. If a signal fails to be marked, there is an
    actual such gate both of whose parents are ready. Earlier occurrences
    of the same numerical output cannot invalidate this assertion. -/
theorem first_missing (lay : Layout b) (ok : Legal l) (s : List (Fin n)) (c : Nat) :
    (∀ x ∈ 1 :: labels l, Ready b s c x) ∨
      ∃ z a f, Missing b l s c z a f := by
  have root : Ready b s c 1 := fun h => False.elim (lay.paid (lay.requested h))
  induction ok with
  | nil =>
    left
    simpa using root
  | @step g tail _ left right _ _ ih =>
    rcases ih with good | ⟨z, a, f, m⟩
    · by_cases hz : Ready b s c g.z
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact root
        rcases List.mem_cons.mp (show x ∈ g.z :: labels tail from hx) with rfl | hx
        · exact hz
        · exact good x (List.mem_cons_of_mem 1 hx)
      · right
        have hc : b.copy g.z = some c := by
          by_cases he : b.copy g.z = some c
          · exact he
          · exact False.elim (hz fun h => False.elim (he h))
        exact ⟨g.z, g.a, g.b, hc, fun h => hz (fun _ => h),
          Or.inl List.mem_cons_self, earlier left, earlier right,
          good g.a left, good g.b right⟩
    · exact Or.inr ⟨z, a, f, m.keep⟩

private theorem pay_helper {x : Nat} (hx : x ∈ 1 :: labels l) (ord : ¬ Ordinary b x) :
    x ∈ helpers b l := by
  refine helper_iff.mpr ⟨?_, ord⟩
  rcases List.mem_cons.mp hx with rfl | hm
  · exact False.elim (ord List.mem_cons_self)
  · exact hm

private theorem single_impossible (clean : Clean b l s c) (ok : Legal l)
    (rules : LocalRules b) (no : ¬ b.accepts s)
    {z h f : Nat} (m : Missing b l s c z h f)
    (hh : h ∈ helpers b l) (hf : Ordinary b f) : False := by
  obtain ⟨d, t, a, ⟨tc, oa, step⟩, neq, loc, idx⟩ :=
    clean.one h hh z f ⟨m.output, hf, m.step⟩
  exact rules.one no m.output m.absent hf m.rightOK (m.step.eqn ok)
    tc oa (step.eqn ok) neq loc idx

/-- A clean copy of a covered output cannot evaluate to false. -/
theorem Clean.accepts (clean : Clean b l s c) (lay : Layout b)
    (ok : Legal l) (all : Covers b l) (rules : LocalRules b) : b.accepts s := by
  by_cases yes : b.accepts s
  · exact yes
  exfalso
  rcases first_missing lay ok s c with good | ⟨z, a, f, m⟩
  · have out := lay.terminal clean.range
    exact yes (lay.result clean.range
      (good _ (List.mem_cons_of_mem 1 (all (lay.requested out))) out))
  by_cases oa : Ordinary b a
  · by_cases of' : Ordinary b f
    · exact rules.zero yes m.output m.absent oa of' m.leftOK m.rightOK (m.step.eqn ok)
    · exact single_impossible clean ok rules yes m.flip (pay_helper m.right of') oa
  have ah := pay_helper m.left oa
  by_cases of' : Ordinary b f
  · exact single_impossible clean ok rules yes m ah of'
  · exact clean.pair a ah f (pay_helper m.right of') ⟨z, m.output, m.step⟩

/-- This theorem does not assume a program has been deduplicated. -/
theorem extract_core (lay : Layout b) (ok : Legal l) (all : Covers b l)
    (small : PairLimit b l) (rules : LocalRules b)
    (bound : l.length ≤ b.targets.length + n) :
    ∃ s : List (Fin n), s.Nodup ∧ b.accepts s ∧
      s.length ≤ (helpers b l).length ∧ b.targets.length + s.length ≤ l.length := by
  have he := helper_budget lay all
  obtain ⟨s, c, nd, len, clean⟩ := allocation small (by omega)
  exact ⟨s, nd, clean.accepts lay ok all rules, len, by omega⟩

end Excess
