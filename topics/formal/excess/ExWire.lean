import ExClosure

/-!
A move adds one available public word to an active signal, allowing
dyadic translations and either sign. The detour may lead to either c
or d because the final difference can use either input orientation.
-/

namespace Excess.Construction

abbrev Path := Fin 7 → Nat

structure Wire where
  direct : Nat
  bypass : Nat
  other : Nat
  path : Path

def Paid (xs : List Nat) (x : Nat) : Prop := x ∈ xs ∧ x % 2 = 1

def Move (xs : List Nat) (x y : Nat) : Prop :=
  Paid xs y ∧ ∃ u, Can xs u ∧ Mix y x u

structure Chain (xs : List Nat) (c d y : Nat) (path : Path) : Prop where
  first : Paid xs (path 0)
  start : Mix (path 0) c d
  next : ∀ i : Fin 6, Move xs (path i.castSucc) (path i.succ)
  finish : Move xs (path 6) y

structure Link (xs : List Nat) (x y : Nat) (w : Wire) : Prop where
  direct : Move xs x w.direct
  detour : Move xs x w.bypass
  other : Move xs w.bypass w.other
  chain : Chain xs w.direct w.other y w.path

def Piece (w : Wire) (v : Nat) : Prop :=
  v = w.direct ∨ v = w.bypass ∨ v = w.other ∨ ∃ i, v = w.path i

variable {xs ys : List Nat} {x y c d : Nat} {p : Path} {w : Wire}

theorem Move.go (h : Move xs x y) (sub : xs ⊆ ys) (ready : Can ys x) : Can ys y := by
  obtain ⟨⟨mem, odd⟩, u, pub, e⟩ := h
  exact Can.mix (sub mem) odd e ready (pub.extend sub)

theorem Chain.go (h : Chain xs c d y p) (sub : xs ⊆ ys)
    (hc : Can ys c) (hd : Can ys d) :
    Can ys y ∧ ∀ i, Can ys (p i) := by
  have covers : ∀ i : Fin 7, Can ys (p i) := by
    intro i
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => exact Can.mix (sub h.first.1) h.first.2 h.start hc hd
    | succ j ih =>
      exact (h.next ⟨j, by omega⟩).go sub (ih (by omega))
  exact ⟨h.finish.go sub (covers 6), covers⟩

theorem Link.go (h : Link xs x y w) (sub : xs ⊆ ys)
    (ready : Can ys x) : Can ys y ∧ ∀ v, Piece w v → Can ys v := by
  have a := h.direct.go sub ready
  have b := h.detour.go sub ready
  have z := h.other.go sub b
  obtain ⟨last, trail⟩ := h.chain.go sub a z
  refine ⟨last, ?_⟩
  intro v hv
  rcases hv with rfl | rfl | rfl | ⟨i, rfl⟩
  · exact a
  · exact b
  · exact z
  · exact trail i

end Excess.Construction
