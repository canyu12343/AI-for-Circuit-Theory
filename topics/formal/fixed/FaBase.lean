import Std

namespace Fixed

/-- A signed monomial. True denotes a positive summand. -/
structure Term where
  pos : Bool
  exp : Int
  deriving DecidableEq, Repr

/-- A common signed shift applied to a list of addresses. -/
structure Word where
  coef : Term
  addr : List Int
  deriving DecidableEq, Repr

def Term.atAddr (c : Term) (i : Int) : Term := ⟨c.pos, c.exp + i⟩

def Word.terms (w : Word) : List Term := w.addr.map w.coef.atAddr

/-- Nonnegative exponents after clearing a common power-of-two denominator. -/
def Proper (k : Int) (l : List Term) : Prop := ∀ x ∈ l, 0 ≤ x.exp + k

def Term.eval (k : Int) (x : Term) : Int :=
  if x.pos then 2 ^ (x.exp + k).toNat else -(2 ^ (x.exp + k).toNat)

/-- Evaluate the integer identity after a common exponent translation. -/
def score (k : Int) (l : List Term) : Int := (l.map (Term.eval k)).sum

def near (x y : Term) : Prop := x.exp ≤ y.exp + 896 ∧ y.exp ≤ x.exp + 896

variable {k : Int} {l r : List Term} {x y : Term}

@[simp] theorem score_nil : score k [] = 0 := rfl

@[simp] theorem score_cons : score k (x::l) = x.eval k + score k l := by
  simp [score]

@[simp] theorem score_append : score k (l ++ r) = score k l + score k r := by
  simp [score]

@[simp] theorem proper_cons :
    Proper k (x::l) ↔ 0 ≤ x.exp + k ∧ Proper k l := by
  simp [Proper]

@[simp] theorem proper_append :
    Proper k (l ++ r) ↔ Proper k l ∧ Proper k r := by
  simp [Proper]
  grind

theorem score_perm (h : l.Perm r) : score k l = score k r :=
  by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [score_cons]; omega
    | trans _ _ ih it => exact ih.trans it

theorem proper_perm (h : l.Perm r) : Proper k l ↔ Proper k r :=
  ⟨fun p t m => p t (h.mem_iff.mpr m), fun p t m => p t (h.mem_iff.mp m)⟩

theorem Term.ne_eval_zero (k : Int) (x : Term) : x.eval k ≠ 0 := by
  have p : (0 : Int) < 2 ^ (x.exp + k).toNat := Int.pow_pos (by decide)
  unfold Term.eval
  split <;> omega

end Fixed
