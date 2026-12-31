import FtMagnitude
import FrBasis

namespace Fixed.Ratios
open Four

/-- Two signed terms on two different letter addresses. Signs are not fixed
    by the intended slot pairing. -/
structure Slot where
  fst : Token
  snd : Token
  apart : fst.1 ≠ snd.1

namespace Slot

def axis (S : Slot) : Pair :=
  ⟨S.fst.1,S.snd.1,S.fst.2.exp - S.snd.2.exp⟩

def tokens (S : Slot) := [S.fst,S.snd]

def accepts (S : Slot) (k : Int) : Prop := Proper k (coeffs S.tokens)

def entry (S : Slot) (k : Int) (i : Axis) : Int := score k (coeffs (single i S.tokens))

variable {P Q R : Slot} {i : Axis} {k : Int}

theorem absTerm (t : Term) (j : Int) :
    (t.eval j).natAbs = 2 ^ (t.exp + j).toNat := by
  unfold Term.eval
  split <;> simp only [Int.natAbs_neg, Int.natAbs_pow] <;> rfl

theorem missing (h : ¬P.axis.present i) : P.entry k i = 0 := by
  simp only [Pair.present,axis,not_or] at h
  simp [tokens,entry,single,coeffs,Ne.symm h.1,Ne.symm h.2]

theorem absolute {e : Int} (h : P.axis.atExp P.snd.2.exp i e) (hk : P.accepts k) :
    (P.entry k i).natAbs = 2^(e+k).toNat ∧ 0 ≤ e+k := by
  simp [accepts,coeffs,tokens] at hk
  simp only [Pair.atExp,axis] at h
  rcases h with ⟨rfl,h⟩|⟨rfl,rfl⟩
  · rw [show e=P.fst.2.exp by omega]
    simp [entry,tokens,single,coeffs,P.apart.symm,absTerm,hk.1]
  · simp [entry,tokens,single,coeffs,P.apart,absTerm,hk.2]

theorem hasExp (h : P.axis.present i) :
    ∃ e, P.axis.atExp P.snd.2.exp i e := by
  rcases h with h|h
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · exact ⟨_,.inr ⟨h,rfl⟩⟩

theorem matchPair {e : Int} (hp : P.accepts k) (hq : Q.accepts k)
    (he : P.axis.atExp P.snd.2.exp i e) (h : Q.axis.present i)
    (hz : P.entry k i + Q.entry k i = 0) :
    Q.axis.atExp Q.snd.2.exp i e := by
  obtain ⟨e',he'⟩ := hasExp h
  obtain ⟨v1,g1⟩ := absolute he hp
  obtain ⟨v2,g2⟩ := absolute he' hq
  have eq : 2^(e+k).toNat = (2:Nat)^(e'+k).toNat := by omega
  have u := (Nat.pow_le_pow_iff_right (show (1:Nat)<2 by decide)).mp (Nat.le_of_eq eq)
  have v := (Nat.pow_le_pow_iff_right (show (1:Nat)<2 by decide)).mp (Nat.le_of_eq eq.symm)
  rwa [show e=e' by omega]

theorem contact (hp : P.accepts k) (hq : Q.accepts k) (hr : R.accepts k)
    (hz : ∀ i, P.entry k i + Q.entry k i + R.entry k i = 0) :
    P.axis.touch Q.axis R.axis P.snd.2.exp Q.snd.2.exp R.snd.2.exp := by
  intro i e he
  have z := hz i
  by_cases iq : Q.axis.present i
  · by_cases ir : R.axis.present i
    · exact .inr (.inr ⟨iq,ir⟩)
    rw [missing ir] at z
    exact .inl (matchPair hp hq he iq (by omega))
  rw [missing iq] at z
  by_cases ir : R.axis.present i
  · exact .inr (.inl (matchPair hp hr he ir (by omega)))
  rw [missing ir] at z
  have h := (absolute he hp).1
  have pos : 0 < (2:Nat)^(e+k).toNat := Nat.pow_pos (by decide)
  omega

def three (P Q R : Slot) := P.tokens ++ Q.tokens ++ R.tokens

theorem projected (hk : Proper k (coeffs (three P Q R)))
    (hz : ∀ i, score k (coeffs (single i (three P Q R))) = 0) :
    P.axis.link Q.axis R.axis := by
  simp only [three,coeffs,List.map_append,proper_append] at hk
  have hz' : ∀ i, P.entry k i + Q.entry k i + R.entry k i = 0 := by
    intro i
    simpa only [three,entry,single,List.filter_append,coeffs,List.map_append,score_append] using hz i
  obtain ⟨⟨h1,h2⟩,h3⟩ := hk
  exact ⟨_,_,_,contact h1 h2 h3 hz', contact h2 h3 h1 (by intro i; have := hz' i;omega),
    contact h3 h1 h2 (by intro i; have := hz' i;omega)⟩

end Slot
end Fixed.Ratios
