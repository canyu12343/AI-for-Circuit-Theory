import ExPalette
import ExTests

/-!
Only a one-edge incidence check per role is needed. Even a triangle
assembled from three different tiles is safe, so repeated inputs and
identification of boundary vertices need no special triangle case.
-/

namespace Excess.Palette

variable {p q r : Prop} {x y z : Nat}

def Match (x y : Nat) (p : Prop) : Prop :=
  ∃ a : Stripe, Member a ∧
    ((x = a.src ∧ y = a.dst) ∨ (x = a.dst ∧ y = a.src)) ∧
    (p ↔ a.lit = true)

theorem Match.flip (h : Match x y p) : Match y x p := by
  obtain ⟨a, mem, dir, flag⟩ := h
  exact ⟨a, mem, by grind, flag⟩

theorem Match.hot (h : Match x y p) (hp : p) : (mask x).testBit y = true := by
  obtain ⟨a, mem, dir, flag⟩ := h
  have ok := mem.checked
  rw [check, ite_eq_left (flag.mp hp), Bool.and_eq_true] at ok
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ok.1
  · exact ok.2

theorem Match.cold (h : Match x y p) (hp : ¬ p) : mask x &&& mask y = 0 := by
  obtain ⟨a, mem, dir, flag⟩ := h
  have ok := mem.checked
  have off : ¬ a.lit = true := fun e => hp (flag.mpr e)
  rw [check, ite_eq_right off] at ok
  rcases dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eq_of_beq ok
  · rw [Nat.and_comm]
    exact eq_of_beq ok

theorem close (a : Match x z p) (d : Match z y q) (e : Match x y r)
    (hp : p) (hq : q) : r := by
  by_cases hr : r
  · exact hr
  have m := congrArg (fun u : Nat => u.testBit z) (e.cold hr)
  rw [Nat.testBit_and, a.hot hp, d.flip.hot hq, Nat.zero_testBit] at m
  contradiction

private theorem trueEq (h : p) : p = True :=
  propext ⟨fun _ => True.intro, fun _ => h⟩

private theorem falseEq (h : ¬ p) : p = False :=
  propext ⟨h, False.elim⟩

theorem face (a : Match x z p) (d : Match z y q) (e : Match x y r) : Face p q r := by
  have pq := close a d e
  have qr := close d e.flip a.flip
  have rp := close e.flip a d.flip
  by_cases hp : p
  · by_cases hq : q
    · rw [trueEq hp, trueEq hq, trueEq (pq hp hq)]
      exact .publicEdge True
    · have hr : ¬ r := fun h => hq (rp h hp)
      rw [trueEq hp, falseEq hq, falseEq hr]
      exact .publicEdge False
  · by_cases hq : q
    · have hr : ¬ r := fun h => hp (qr hq h)
      rw [falseEq hp, trueEq hq, falseEq hr]
      exact .swap (.publicEdge False)
    · rw [falseEq hp, falseEq hq]
      by_cases hr : r
      · rw [trueEq hr]
        exact .rotate (.publicEdge False)
      · rw [falseEq hr]
        exact .wire False False id

/-- A static certificate checks one edge at a time, without quantifying
    over triangles or asking for a solution of a circuit program. -/
def Tiled {n : Nat} (b : Board n) (E : Table n) : Prop :=
  ∀ (s : List (Fin n)) (c : Nat), ¬ b.accepts s →
    ∃ color : Node n → Nat, ∀ {u v : Node n} {p : Prop},
      Side b E s c u v p → Match (color u) (color v) p

theorem Tiled.triangles {n : Nat} {b : Board n} {E : Table n} (h : Tiled b E) :
    Triangles b E := by
  intro s c no u v w _ _ _ p q r a d e
  obtain ⟨color, matching⟩ := h s c no
  exact face (matching a) (matching d) (matching e)

theorem Tiled.certify {n w : Nat} {b : Board n} {E : Table n} (tiles : Tiled b E)
    (lay : Layout b) (pos : Positions b E) (tests : Short.Tests b E w) :
    Certified b E := tests.certify lay pos tiles.triangles

end Excess.Palette
