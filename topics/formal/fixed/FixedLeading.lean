import FzExact
namespace Fixed.Probes
open Ratios Four.Power

theorem last64 {N : Net 64} {k : Nat} (h : N.Realizes) (g : N.LastOnly k) :
    6148914662564517197 ≤ k := by
  have e := Net.lastForced h (by decide) g
  exact (show ∀ j : Nat, 18446744073709551616 ≤ 3*j+86016000025 →
    6148914662564517197 ≤ j by intro j;omega) _ e

/-- The two lower bounds apply even with unspecified target positions.
    The individual shift bound requires an unshifted branch at each
    node of the three small trees, but no cap on its other shift.
    One physical witness attains both bounds up to additive constants. -/
theorem leading :
    ∃ C R : Nat, ∀ m, 2 ≤ m →
      ((m%2=0 → 3*Build.level m+1=2^m) ∧ (m%2≠0 → 3*Build.level m=2^m+1)) ∧
      guardOdd.natAbs < 2^(C+3*m) ∧
      (∀ i : Assignment.Slot m, (request i.val).natAbs < 2^(C+3*m)) ∧
      (∃ N : Net m, Build.Physical N ∧ N.Realizes ∧ Build.Bounded N (R+Build.level m)) ∧
      (∀ i : Assignment.Slot m, AtDepth 6 (request i.val) ∧
        ∀ d, AtDepth d (request i.val) → 6 ≤ d) ∧
      (∀ N : Net m, N.Realizes →
        (∀ w, (N.X m).natAbs < 2^w → 2^m ≤ 3*(max w 12800000002+12800000002)+4) ∧
        (∀ k, N.LastOnly k → 2^m ≤ 3*k+86016000025) ∧
        (∀ k, N.LocalLimit k → 2^m ≤ 3*(max (3*(k+1)+1) 12800000002+12800000002)+4)) := by
  obtain ⟨C,h⟩ := main
  obtain ⟨R,f⟩ := Build.upper
  refine ⟨C,R,fun m hm => ?_⟩
  obtain ⟨p,q,_,d,u⟩ := h m hm
  refine ⟨Build.level_eq m,p,q,f m,d,fun N hN => ?_⟩
  exact ⟨(u N hN).1,fun _ => Net.lastForced hN hm,(u N hN).2⟩

#print axioms leading
#print axioms last64
#print axioms Net.locked
end Fixed.Probes
