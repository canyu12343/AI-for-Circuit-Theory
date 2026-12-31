import FaCode

namespace Fixed.Four.Power.Label

theorem offered (s : Label) : Offered system P s.words := by
  have b : ∀ i, letter (basic i) := fun i => .inr ⟨i,rfl⟩
  have t : ∀ i, letter (twice i) := fun i => .inr ⟨i,rfl⟩
  have d0 : letter last := .inl rfl
  apply menu
  · cases s <;> simp [words]
  cases s <;> simp [words,b,t,d0]

theorem basic_score (i : Fin 3) : score 0 (basic i).terms = weight (book.words i) := by
  unfold basic
  rw [word_mul (by decide) (book.nonneg i)]
  simp [Term.eval]

theorem twice_score (i : Fin 3) : score 0 (twice i).terms = 2*weight (book.words i) := by
  unfold twice
  rw [word_mul (by decide) (book.nonneg i)]
  simp [Term.eval]

theorem last_score : score 0 last.terms = weight D := by
  unfold last
  rw [word_mul (by decide) bridgeD.positive]
  simp [Term.eval]

theorem sum_words (s : Label) : score 0 (s.words.flatMap Word.terms) = s.total := by
  cases s <;> simp only [words,total,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    score_append,basic_score,twice_score,last_score]

theorem basic_fit (i : Fin 3) : Proper 0 (basic i).terms :=
  word_proper (by decide) (book.nonneg i)

theorem twice_fit (i : Fin 3) : Proper 0 (twice i).terms :=
  word_proper (by decide) (book.nonneg i)

theorem last_fit : Proper 0 last.terms :=
  word_proper (by decide) bridgeD.positive

theorem fit (s : Label) : Proper 0 (s.words.flatMap Word.terms) := by
  cases s <;> simp only [words,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    proper_append,basic_fit,twice_fit,last_fit,and_self]

theorem coefficients (s : Label) : Proper 0 (s.words.map Word.coef) := by
  have last0 : 0 ≤ last.coef.exp := Int.le_refl 0
  have prim0 : ∀ i, 0 ≤ (basic i).coef.exp := fun _ => Int.le_refl 0
  have two0 : ∀ i, 0 ≤ (twice i).coef.exp := fun _ => by change (0:Int)≤1; decide
  cases s <;> simp [Proper,words,last0,prim0,two0]

theorem force (s : Label) {V : Int} {fv : Nat} {kv : Int} {r : List Term}
    (vfit : Proper kv r) (vval : score kv r = 2^fv*V) (cap : r.length ≤ 26)
    {u v a t : Nat} {α β : Bool}
    (probe : times true u guardOdd + times true a s.value =
      times α v guardOdd + times β t V) :
    α=true ∧ u=v ∧ ∃d : Nat, V=times β d s.value :=
  guard_integer bridgeP s.offered guard_scaled s.fit
    (s.sum_words.trans s.scaled) s.odd vfit vval cap probe

def represented (s : Label) (β : Bool) (d : Nat) : List Word :=
  s.words.map (shiftWord β ((d:Int)-s.shift))

/-- The physical parent V is a sum of the original full letters at a common
    signed shift. The shift may be negative, and s.shift clears it. -/
theorem represent (s : Label) {V : Int} {β : Bool} {d : Nat}
    (e : V=times β d s.value) :
    let w := s.represented β d;
    Proper s.shift (w.map Word.coef) ∧ Proper s.shift (w.flatMap Word.terms) ∧
    score s.shift (w.flatMap Word.terms)=2^s.shift*V := by
  have h := transport_words s.fit (s.sum_words.trans s.scaled) e
  simp only [Int.zero_add] at h
  refine ⟨?_,h⟩
  intro x m
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mu
  have a := s.coefficients w.coef (List.mem_map.mpr ⟨w,mw,rfl⟩)
  simp only [shiftWord,shiftTerm]
  omega

#print axioms force
#print axioms represent
end Fixed.Four.Power.Label
