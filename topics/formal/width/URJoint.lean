import URReduce
import PeakBound
namespace Safe.UR
open Gap

/-- At most two auxiliary fundamentals. Simultaneous peak, asymmetric exponent and length limits. -/
theorem bound (w n:Nat) (T:List Int) (hw:14≤w) (nd:T.Nodup) (no1:1∉T)
    (fit:Fits w T) (budget:n≤T.length+2) :
    (∃l,Capped (2*w+w/2-3) (·≤max (2*w) (w-4+3*((w-4)/2))) l ∧ Outputs T l ∧
      (∀x∈l,x≤Peak.limit w) ∧ Fits (3*w-7) l ∧ l.length≤n) ↔
      ∃l,Circuit l ∧ Outputs T l ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,o,_,_,k⟩
    exact ⟨l,c.circuit,o,k⟩
  intro free
  have ok := (Peak.bound w n T hw nd no1 fit budget).mpr free
  have pos : 0≤Peak.limit w := Int.le_trans (Int.le_of_lt (Safe.Dual.positive _)) (Peak.mid_limit hw)
  rw [←Int.toNat_of_nonneg pos] at ok
  obtain ⟨l,c,o,b,k⟩ := (preserving hw nd no1 fit budget (Peak.limit w).toNat).mpr ok
  rw [Int.toNat_of_nonneg pos] at b
  rw [←formula hw]
  exact ⟨l,c,o,b,fun x hx=>Int.lt_of_le_of_lt (b x hx) (Peak.narrower hw),k⟩

/-- A feasible two-extra budget preserves a global optimum within all three caps. -/
theorem optimum (w:Nat) (T:List Int) (hw:14≤w) (nd:T.Nodup) (no1:1∉T)
    (fit:Fits w T) (incumbent:∃l,Circuit l ∧ Outputs T l ∧ l.length≤T.length+2) :
    ∃l,Capped (2*w+w/2-3) (·≤max (2*w) (w-4+3*((w-4)/2))) l ∧ Outputs T l ∧
      (∀x∈l,x≤Peak.limit w) ∧ Fits (3*w-7) l ∧
      ∀m,Circuit m → Outputs T m → l.length≤m.length := by
  obtain ⟨l,c,o,_,best⟩:=Peak.optimum w T hw nd no1 fit incumbent
  obtain ⟨u,cu,ou,le⟩:=incumbent
  have budget:=Nat.le_trans (best u cu ou) le
  obtain ⟨s,cs,os,b,f,k⟩:=(bound w l.length T hw nd no1 fit budget).mpr
    ⟨l,c.circuit,o,Nat.le_refl _⟩
  exact ⟨s,cs,os,b,f,fun m cm om=>Nat.le_trans k (best m cm om)⟩

#print axioms bound
#print axioms optimum
end Safe.UR
