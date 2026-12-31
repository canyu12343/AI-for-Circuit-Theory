import FgForce
import FtDepth
import FpUpper

namespace Fixed.Low
open Ratios Build
open Probes (AtDepth Tree Block)

variable {x y z d v : Int} {t : Tree} {r : Block} {i j : Nat} {N : Net} {m : Nat}

theorem leafCap (h : AtDepth i x) : Short x (2^i) := by
  induction h with
  | root => exact Few.one.short (Nat.two_pow_pos _)
  | @node d x y z _ _ g a b =>
    obtain ⟨u,e,l⟩ := a
    obtain ⟨v,f,r⟩ := b
    exact (Few.join g l r).short (by rw [Nat.pow_succ];omega)

theorem floor (k : Axis) (h : AtDepth i (calTarget k)) : 4 ≤ i := by
  obtain ⟨n,w,p⟩ := leafCap h
  have z := p.enough (board_far k) (Dyadic.same _)
  rw [board_size] at z
  apply Classical.byContradiction
  intro bad
  have u := Nat.pow_le_pow_right (n:=2) (by decide) (show i≤3 by omega)
  omega

theorem Full.at_level (h : Full RealGate i t) : AtDepth i t.value := by
  induction i generalizing t with
  | zero =>
    cases t with
    | one => exact .root
    | fork => contradiction
  | succ i ih =>
    cases t with
    | one => contradiction
    | fork z l r =>
      obtain ⟨a,b,g⟩ := h
      exact .node (ih a) (ih b) g.gate

theorem Pad.level {p : Pad} (h : p.Ready RealGate z d)
    (s : AtDepth 2 z) (t : AtDepth 1 d) : AtDepth 4 p.out :=
  .node (.node s (.node t (Full.at_level h.tail) h.mid.gate) h.left.gate)
    (Full.at_level h.oct) h.out.gate

theorem Test.level (h : Test RealGate r x y z d)
    (a : AtDepth 2 x) (b : AtDepth 2 y) (c : AtDepth 2 z) (e : AtDepth 2 d) :
    AtDepth 4 r.last :=
  .node (.node a b h.1.gate) (.node c e h.2.1.gate) h.2.2.gate

theorem calFour (k : Axis) : AtDepth 4 (calTarget k) := by
  obtain ⟨p,h,e,_⟩ := Emit.pad k
  have pair : AtDepth 2 (Emit.pair k) := by
    have v (j : Axis) : AtDepth 1 (unit j) := .node .root .root (Emit.units _).gate
    rcases tri k with rfl|rfl|rfl
    · exact .node (v _) (v _) Emit.ab.gate
    · exact .node (v _) (v _) Emit.ac.gate
    · exact .node (v _) (v _) Emit.bc.gate
  have u := Pad.level h pair (.node .root .root Emit.make_mark.gate)
  rwa [e] at u

theorem separate (k : Axis) (s : Nat) : calTarget k ≠ ask s := by
  have P : Part (board k) (calTarget k) 16 := Part.whole (board_far k) rfl (board_size k)
  exact P.excludes s

theorem lin {j m : Nat} (p : j<3*m) : Fits (40016+3*m) (ask j) := by
  have u : Fits 16 (unit 0) := by unfold Fits;decide
  have v := u.raised (j:=40000+j) (Nat.le_refl _)
  have d := Emit.mark_fit.widen (show 40000 ≤ 16+(40000+j) by omega)
  exact (d.add v).widen (by omega)

end Fixed.Low
