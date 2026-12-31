import FtGate

namespace Fixed.Ratios
open Four

/-- A common integral multiplier may be chosen to clear a finite
    number of signed powers. -/
def Clears (P : Int → Prop) : Prop :=
  ∃ a : Shift, ∀ s : Shift, P (s.weight*a.weight)

theorem Clears.both {P Q : Int → Prop} (h : Clears P) (g : Clears Q) :
    Clears (fun m => P m ∧ Q m) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  refine ⟨a.times b,fun s => ⟨?_,?_⟩⟩
  · have z := h (s.times b)
    rwa [Shift.act,show s.weight*(a.weight*b.weight) = (s.times b).weight*a.weight by
      rw [Shift.act];ac_rfl]
  · simpa only [Shift.act,Int.mul_assoc] using g (s.times a)

theorem Clears.use {P : Int → Prop} (h : Clears P) : ∃ m, P m := by
  obtain ⟨a,h⟩ := h
  exact ⟨_,h Shift.one⟩

def Scored (B : Book) (P : Pair) (v : Int) : Prop :=
  ∃ L : Slot, L.axis=P ∧ L.accepts 0 ∧ score 0 (B.expand L.tokens) = v

def ScoredLetter (d : List Int) (v : Int) : Prop :=
  ∃ p : Term, 0 ≤ p.exp + 0 ∧ score 0 (Word.mk p d).terms = v

variable {B : Book} {d : List Int} {A : Pair} {x : Int}

theorem Decode.clears (rep : Decode B A x) (r : Shift) :
    Clears (fun m => Scored B A (m*(r.weight*x))) := by
  obtain ⟨a,b,c,ne,he,eq⟩ := rep
  refine ⟨c,fun s => ?_⟩
  let p := (s.times r).times a
  let q := (s.times r).times b
  let L : Slot := ⟨(A.left,p.term),(A.right,q.term),ne⟩
  refine ⟨L,?_,?_,?_⟩
  · cases A with | mk i j e =>
      simp only [Slot.axis,L,p,q,Shift.term_exp,Shift.n_times,Pair.mk.injEq]
      simp only at he
      exact ⟨trivial,trivial,by omega⟩
  · simp [Slot.accepts,Slot.tokens,coeffs,L,Proper]
  · change score 0 ((Word.mk p.term (B.words A.left)).terms ++
        ((Word.mk q.term (B.words A.right)).terms ++ [])) = _
    rw [List.append_nil,score_append,word_mul (by simp) (B.nonneg A.left),
      word_mul (by simp) (B.nonneg A.right), Shift.term_eval,Shift.term_eval]
    simp only [p,q,Shift.act]
    rw [Int.mul_assoc _ a.weight,Int.mul_assoc _ b.weight,←Int.mul_add,eq]
    ac_rfl

theorem Dyadic.clears (nonnegative : ∀ i ∈ d, 0 ≤ i) (rep : Dyadic x (weight d))
    (r : Shift) : Clears (fun m => ScoredLetter d (m*(r.weight*x))) := by
  obtain ⟨u,v,eq⟩ := rep
  refine ⟨u, fun s => ⟨((s.times r).times v).term, by simp; omega,?_⟩⟩
  rw [word_mul (by simp; omega) nonnegative,Shift.term_eval,Shift.act,Shift.act,Int.mul_assoc _ v.weight,
    ←eq]
  ac_rfl

end Fixed.Ratios
