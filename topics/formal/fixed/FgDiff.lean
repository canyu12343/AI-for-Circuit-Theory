import FgBoard
namespace Fixed.Low
open Ratios

/-- Two finite sets, packed as integer masks. They merely supply
    candidate owners for private differences. All ownership assertions
    are checked directly against the three lists of literal positions. -/
def owner (d : Nat) : Axis :=
  if ((0x800100000000000000000000081000600004008801100020002100600b40cc0e13154c20580240021020b09130872985a8aced1922866072c16e435d5e9fe00 : Nat) >>> d) % 2=1 then 0
  else if ((0x1000200000010002000000000000100020000000000000000010000000020100100022200040009020082002400400810210006000100808003000448003500100024a218808200c40081480148423114000b01b05001c0825020864003014281110304408088908268134a00048000 : Nat) >>> d) % 2=1 then 1 else 2

def permit (i : Axis) (d : Nat) :=
  d=105 ∨ d=small (hue i 0) ∧ i≠0 ∨ d=small (hue i 1) ∧ i≠1 ∨
    d=small (hue i 2) ∧ i≠2 ∨
    owner d=i ∧ d≠15 ∧ d≠21 ∧ d≠35

instance (i : Axis) (d : Nat) : Decidable (permit i d) := by unfold permit;infer_instance

theorem table (i : Axis) : ∀ a ∈ board i, ∀ b ∈ board i, a<b → permit i (b-a) := by
  rcases tri i with rfl|rfl|rfl <;> decide

theorem arise {i : Axis} {d : Nat} (h : inDiff i d) : permit i d := by
  obtain ⟨a,u,b,v,lt,e⟩ := h
  have := table i a u b v lt
  rwa [show b-a=d by omega] at this

theorem twoDiff {i j : Axis} {d : Nat} (ne : i≠j) (p : inDiff i d) (q : inDiff j d) :
    d=105 ∨ d=small (hue i j) := by
  have a := arise p
  have b := arise q
  rcases tri i with rfl|rfl|rfl <;> rcases tri j with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | (simp [permit,hue,small] at a b ⊢; grind)

#print axioms twoDiff
end Fixed.Low
