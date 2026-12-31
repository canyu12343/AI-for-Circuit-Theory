import FgTile
namespace Fixed.Low
open Ratios
open Probes (Tree Block)

variable {m n : Nat} {t : Tree} {p : Pad} {a b c d x y v : Int} {N : Net}

def Short (v : Int) (n : Nat) := ∃ k ≤ n, Few v k

theorem Few.short {a b : Nat} (h : Few v a) (e : a ≤ b) : Short v b :=
  ⟨a,e,h⟩

theorem Short.le {a b : Nat} (h : Short v a) (e : a ≤ b) : Short v b := by
  obtain ⟨k,g,z⟩ := h
  exact ⟨k,Nat.le_trans g e,z⟩

theorem Full.size (h : Full Gate n t) :
    Few t.value (2^n) ∧ ∀ u, t.uses u → Short u (2^n) := by
  induction n generalizing t with
  | zero =>
    cases t with
    | one =>
      refine ⟨Few.one,?_⟩
      intro u e
      change u=1 at e
      exact e.symm ▸ Few.one.short (Nat.le_refl 1)
    | fork => contradiction
  | succ n ih =>
    cases t with
    | one => contradiction
    | fork z l r =>
      obtain ⟨h1,h2,g⟩ := h
      obtain ⟨a,ha⟩ := ih h1
      obtain ⟨b,hb⟩ := ih h2
      rw [Nat.pow_succ,Nat.mul_two]
      have s := Few.join g a b
      refine ⟨s,fun u e => ?_⟩
      rcases e with rfl|e|e
      · exact s.short (Nat.le_refl _)
      · exact (ha _ e).le (Nat.le_add_right _ _)
      · exact (hb _ e).le (Nat.le_add_right _ _)

theorem Pad.light (h : p.Ready Gate a d) (ha : Few a 4) (hd : Few d 2)
    (use : p.Hits v) : v=p.out ∨ Short v 14 := by
  obtain ⟨two,ltwo⟩ := Full.size h.tail
  obtain ⟨_,big⟩ := Full.size h.oct
  have mid := Few.join h.mid hd two
  have left := Few.join h.left ha mid
  rcases use with e|e|rfl|rfl|e
  · exact .inr ((ltwo _ e).le (by decide))
  · exact .inr ((big _ e).le (by decide))
  · exact .inr (mid.short (by decide))
  · exact .inr (left.short (by decide))
  · exact .inl e

theorem Test.light {t : Block} (q : Test Gate t x y a d)
    (hx : Few x 4) (hy : Few y 4) (ha : Few a 4) (hd : Few d 2)
    (use : t.uses v) : Short v 14 := by
  have l := Few.join q.1 hx hy
  have r := Few.join q.2.1 ha hd
  rcases use with rfl|rfl|rfl
  · exact l.short (by decide)
  · exact r.short (by decide)
  · exact (Few.join q.2.2 l r).short (by decide)

namespace Net.Run
variable (h : N.Run Gate m)
include h
theorem initFew (j : Axis) : Few (N.leaf j) 2 :=
  Few.join (h.first j) Few.one Few.one

theorem dFew : Few N.d 2 :=
  Few.join h.tag Few.one Few.one

theorem pairFew (j : Axis) : Few (N.pair j) 4 := by
  rcases tri j with rfl|rfl|rfl
  · exact Few.join h.ab (h.initFew _) (h.initFew _)
  · exact Few.join h.ac (h.initFew _) (h.initFew _)
  · exact Few.join h.bc (h.initFew _) (h.initFew _)

theorem fewB (i : Nat) : Few (N.b i) 2 := by unfold Net.b;split <;> exact h.initFew _
theorem fewC (i : Nat) : Few (N.c i) 2 := by unfold Net.c;split <;> exact h.initFew _

theorem stepFew {i : Nat} (hi : i < m) :
    Few (N.X i) 4 ∧ Few (N.X (i+1)) 4 ∧ Few (N.Y i) 4 ∧ Few (N.Z i) 4 := by
  refine ⟨?_,Few.join (h.makeX _ hi) (h.initFew _) (h.fewC _),
    Few.join (h.makeY _ hi) (h.initFew _) (h.fewC _),Few.join (h.makeZ _ hi) (h.fewB _) (h.fewC _)⟩
  cases i with
  | zero => rw [h.start];exact h.pairFew _
  | succ i => exact Few.join (h.makeX i (by omega)) (h.initFew _) (h.fewC _)

theorem padOnly (hit : N.Hits m v) :
    (∃ j, v=(N.pad j).out) ∨ Short v 14 := by
  rcases hit with rfl|rfl|⟨j,rfl|rfl|p⟩|⟨i,hi,e⟩
  · exact .inr (Few.one.short (by decide))
  · exact .inr (h.dFew.short (by decide))
  · exact .inr ((h.initFew _).short (by decide))
  · exact .inr ((h.pairFew _).short (by decide))
  · exact (Pad.light (h.pads j) (h.pairFew j) h.dFew p).imp_left (fun z => ⟨j,z⟩)
  right
  obtain ⟨x,a,b,c⟩ := h.stepFew hi
  rcases e with rfl|rfl|rfl|⟨j,u⟩
  · exact a.short (by decide)
  · exact b.short (by decide)
  · exact c.short (by decide)
  rcases tri j with rfl|rfl|rfl
  · exact Test.light (h.one i hi) x b (h.pairFew _) h.dFew u
  · have pair : Few (N.alt i) 4 := by unfold Net.alt;split <;> exact h.pairFew _
    exact Test.light (h.two i hi) b c pair h.dFew u
  · exact Test.light (h.three i hi) x c a h.dFew u
end Net.Run
end Fixed.Low
