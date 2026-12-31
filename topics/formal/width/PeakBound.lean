import PeakCore
import SevenBound
namespace Safe.Peak
open Gap

theorem classification : Classification :=
  from_coarse Seven.classification

theorem bound (w n : Nat) (T : List Int) (hw : 14≤w) (nd : T.Nodup) (no1 : 1∉T)
    (fit : Fits w T) (budget : n≤T.length+2) :
    (∃ l, Circuit l ∧ Outputs T l ∧ (∀x∈l,x≤limit w) ∧ l.length≤n) ↔
      ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n :=
  Graph.bound w n T hw nd no1 fit budget classification

theorem optimum (w : Nat) (T : List Int) (hw : 14≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T)
    (incumbent : ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤T.length+2) :
    ∃ l, Capped (3*w-7) (·≤3*w-7) l ∧ Outputs T l ∧ (∀x∈l,x≤limit w) ∧
      ∀ m, Circuit m → Outputs T m → l.length≤m.length := by
  obtain ⟨l,c,o,_,best⟩ := Seven.optimum w T (by omega) nd no1 fit incumbent
  obtain ⟨u,cu,ou,le⟩ := incumbent
  have budget := Nat.le_trans (best u cu ou) le
  obtain ⟨s,cs,os,small,short⟩ := (bound w l.length T hw nd no1 fit budget).mpr
    ⟨l,c.circuit,o,Nat.le_refl _⟩
  have fits : Fits (3*w-7) s := fun x hx => Int.lt_of_le_of_lt (small x hx) (narrower hw)
  exact ⟨s,Dyad.cap (by omega) cs fits,os,small,
    fun m cm om => Nat.le_trans short (best m cm om)⟩

#print axioms classification
#print axioms bound
#print axioms optimum
end Safe.Peak
