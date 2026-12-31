import FuRelations
import FuTree

namespace Fixed.Build
open Ratios Four Four.Power

/-- Distinct letters cannot agree up to a signed shift. This application
    needs only the two-occurrence case of the short identity theorem. -/
theorem independent (B : Book) {a b : Fin 3} (ne : a ≠ b) (s : Shift) :
    s.weight*weight (B.words a)+weight (B.words b) ≠ 0 := by
  intro z
  let l : List Token := [(a,s.term),(b,Shift.one.term)]
  have proper : Proper 0 (coeffs l) := by simp [l,coeffs,Proper,Shift.one]
  have eq : score 0 (B.expand l)=0 := by
    change score 0 ((Word.mk s.term (B.words a)).terms ++
      ((Word.mk Shift.one.term (B.words b)).terms ++ [])) = _
    rw [List.append_nil,score_append,word_mul (by simp) (B.nonneg a),
      word_mul (by simp [Shift.one]) (B.nonneg b),Shift.term_eval,Shift.term_eval,
      Shift.value_one,Int.one_mul]
    exact z
  have v := B.project (l:=l) (by simp [l]) (.inr (by simp [l])) proper eq a
  have h := Term.ne_eval_zero 0 s.term
  exact h (by simpa [l,single,coeffs,ne.symm] using v)

theorem notX (i : Nat) : rawX i ≠ 0 := by
  unfold rawX leftLabel
  split
  · exact independent book (a:=0) (b:=1) (by decide) _
  exact independent book (a:=0) (b:=2) (by decide) _

theorem notY (i : Nat) : rawY i ≠ 0 := by
  unfold rawY rightLabel
  split
  · exact independent book (a:=0) (b:=2) (by decide) _
  exact independent book (a:=0) (b:=1) (by decide) _

theorem notZ (i : Nat) : rawZ i ≠ 0 := by
  unfold rawZ leftLabel rightLabel
  split
  · exact independent book (a:=1) (b:=2) (by decide) _
  exact independent book (a:=2) (b:=1) (by decide) _

def repLabel (s : Label) : Rep s.total :=
  ⟨s.value,label_odd s,⟨true,s.shift⟩,s.scaled⟩

noncomputable def repX : (i : Nat) → Rep (rawX i)
  | 0 => ⟨Label.ab.value,label_odd .ab,⟨true,Label.ab.shift⟩,
      initial.trans Label.ab.scaled⟩
  | i+1 => Rep.normalize _ (notX (i+1))

noncomputable def repY (i : Nat) := Rep.normalize _ (notY i)
noncomputable def repZ (i : Nat) := Rep.normalize _ (notZ i)

noncomputable def X (i : Nat) := (repX i).value
noncomputable def Y (i : Nat) := (repY i).value
noncomputable def Z (i : Nat) := (repZ i).value

theorem start : X 0 = Label.ab.value := rfl

theorem makeX (i : Nat) :
    RealGate Label.a.value (rightLabel i).value (X (i+1)) :=
  (repLabel .a).gate (repLabel _) (repX _) (makeRawX i)

theorem makeY (i : Nat) :
    RealGate Label.a.value (rightLabel i).value (Y i) :=
  (repLabel .a).gate (repLabel _) (repY _) (makeRawY i)

theorem makeZ (i : Nat) :
    RealGate (leftLabel i).value (rightLabel i).value (Z i) :=
  (repLabel _).gate (repLabel _) (repZ _) (makeRawZ i)

theorem headFirst (i : Nat) : RealGate (X i) (Y i) Label.bc.value :=
  (repX i).gate (repY i) (repLabel .bc) (rawFirst i)

theorem headSecond (i : Nat) : RealGate (Y i) (Z i) (pairLabel i).value :=
  (repY i).gate (repZ i) (repLabel _) (rawSecond i)

theorem headThird (i : Nat) : RealGate (X i) (Z i) (X (i+1)) :=
  (repX i).gate (repZ i) (repX (i+1)) (rawThird i)

#print axioms independent
#print axioms makeX
#print axioms headFirst
#print axioms headSecond
#print axioms headThird
end Fixed.Build
