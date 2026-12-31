import FaBase

namespace Fixed.Four

abbrev Token := Fin 3 × Term

/-- The nine addresses of the three formal letters. -/
structure Book where
  words : Fin 3 → List Int
  len : ∀ c, (words c).length = 3
  clean : ∀ c, (words c).Nodup
  nonneg : ∀ c x, x ∈ words c → 0 ≤ x
  site : ∀ c d x, x ∈ words c → x ∈ words d → c = d
  step : ∀ c x, x ∈ words c → (32768 : Int) ∣ x
  four : ∀ (l r : List Int), l.length = 4 → r.length = 4 →
    (∀ x ∈ l, ∃ c, x ∈ words c) → (∀ x ∈ r, ∃ c, x ∈ words c) →
    l.sum = r.sum → l.Perm r

def Book.word (B : Book) (t : Token) : Word := ⟨t.2, B.words t.1⟩

def Book.expand (B : Book) (l : List Token) : List Term :=
  l.flatMap (fun t => (B.word t).terms)

def coeffs (l : List Token) : List Term := l.map Prod.snd

def single (c : Fin 3) (l : List Token) : List Token :=
  l.filter (fun t => t.1 == c)

def Reduced (k : Int) (l : List Token) : Prop :=
  ∀ (a b : List Token) (c : Fin 3), (a ++ b).Perm l → a ≠ [] →
    (∀ t ∈ a, t.1 = c) → score k (coeffs a) ≠ 0

def Rainbow (l : List Token) : Prop := ∀ c, ∃ t ∈ l, t.1 = c

end Fixed.Four
