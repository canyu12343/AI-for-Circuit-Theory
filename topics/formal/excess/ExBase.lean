import Std

/-!
The scalar model. A gate has two previous parents and a positive odd label.
Its two coefficients are signed powers of two, with unrestricted integer
exponents. A list of gates is stored in reverse time order. Repeated labels
and repeated use of one operand are allowed.
-/

namespace Excess

def Dyadic (a : Rat) : Prop :=
  ∃ i j : Nat, a * 2^j = 2^i ∨ a * 2^j = -(2^i)

def Mix (z a b : Nat) : Prop :=
  ∃ p q : Rat, Dyadic p ∧ Dyadic q ∧ (z : Rat) = p * a + q * b

theorem Mix.flip {x a b : Nat} (e : Mix x a b) : Mix x b a := by
  obtain ⟨p, q, hp, hq, eq⟩ := e
  exact ⟨q, p, hq, hp, eq.trans (Rat.add_comm _ _)⟩

structure Gate where
  z : Nat
  a : Nat
  b : Nat

abbrev Program := List Gate

def labels (l : Program) : List Nat := l.map Gate.z

@[simp] theorem labels_cons (g : Gate) (l : Program) :
    labels (g :: l) = g.z :: labels l := rfl

@[simp] theorem labels_nil : labels [] = [] := rfl

inductive Legal : Program → Prop
  | nil : Legal []
  | step {g : Gate} {l : Program} (old : Legal l)
      (left : g.a ∈ 1 :: labels l) (right : g.b ∈ 1 :: labels l)
      (odd : g.z % 2 = 1) (eq : Mix g.z g.a g.b) : Legal (g :: l)

def Fired (l : Program) (x a b : Nat) : Prop :=
  Gate.mk x a b ∈ l ∨ Gate.mk x b a ∈ l

theorem Fired.flip {l : Program} {x a b : Nat} (h : Fired l x a b) :
    Fired l x b a := h.symm

theorem Legal.eqn {l : Program} (ok : Legal l) {g : Gate} (gmem : g ∈ l) :
    Mix g.z g.a g.b := by
  induction ok with
  | nil => simp at gmem
  | step _ _ _ _ eq ih =>
    rcases List.mem_cons.mp gmem with rfl | h
    · exact eq
    · exact ih h

theorem Fired.eqn {l : Program} {x a b : Nat} (h : Fired l x a b) (ok : Legal l) :
    Mix x a b := by
  rcases h with h | h
  · exact ok.eqn h
  · exact (ok.eqn h).flip

/-- Number of disjoint logical copies for a circuit with n inputs. -/
def copies (n : Nat) := n * (n + 1) + 2 * n + 1

/--
The requested list is the set of paid normalized labels after deleting all
duplicates and the root. Only full signal labels have a copy number. Other
labels can touch one copy or carry one global input index, or both.
-/
structure Board (n : Nat) where
  targets : List Nat
  copy : Nat → Option Nat
  touch : Nat → Option Nat
  index : Nat → Option (Fin n)
  finish : Nat → Nat
  marked : List (Fin n) → Nat → Prop
  accepts : List (Fin n) → Prop

variable {n : Nat} {b : Board n}

structure Layout (b : Board n) : Prop where
  distinct : b.targets.Nodup
  paid : 1 ∉ b.targets
  odd : ∀ {x}, x ∈ b.targets → x % 2 = 1
  requested : ∀ {x c}, b.copy x = some c → x ∈ b.targets
  location : ∀ {x c}, b.copy x = some c → b.touch x = some c
  untagged : ∀ {x c}, b.copy x = some c → b.index x = none
  terminal : ∀ {c}, c < copies n → b.copy (b.finish c) = some c
  result : ∀ {s c}, c < copies n → b.marked s (b.finish c) → b.accepts s

def Ordinary (b : Board n) (x : Nat) := x ∈ 1 :: b.targets

def Ready (b : Board n) (s : List (Fin n)) (c x : Nat) :=
  b.copy x = some c → b.marked s x

def Allowed (s : List (Fin n)) (i : Option (Fin n)) : Prop :=
  ∀ j, i = some j → j ∈ s

def Covers (b : Board n) (l : Program) : Prop := b.targets ⊆ labels l

def helpers (b : Board n) (l : Program) :=
  (labels l).filter (fun x => decide (x ∉ 1 :: b.targets))

/-- A pair occurrence in this exact program. No order on the parents. -/
def PairHit (b : Board n) (l : Program) (h j c : Nat) : Prop :=
  ∃ x, b.copy x = some c ∧ Fired l x h j

/-- The ordinary parent a may be 1 or any requested label. -/
def SingleHit (b : Board n) (l : Program) (h c t a : Nat) : Prop :=
  b.copy t = some c ∧ Ordinary b a ∧ Fired l t h a

theorem PairHit.flip {l : Program} {h j c : Nat} (g : PairHit b l h j c) :
    PairHit b l j h c := by
  obtain ⟨x, hx, hab⟩ := g
  exact ⟨x, hx, hab.flip⟩

end Excess
