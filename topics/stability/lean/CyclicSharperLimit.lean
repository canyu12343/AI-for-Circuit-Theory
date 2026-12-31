import CyclicSharperFour

/-!
A lower obstruction for the broad rate family in the sparse branch.
These are abstract near rows. No realization by a circuit is assumed.
-/
namespace Breakpoint.Sharper.Four
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

def tuple (a b c d : Int) : Vec Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def exampleShifts (L : Nat) := tuple (69*L) (69*L) (189*L) (212*L)

private theorem evaluate (q : Int) (u : Vec Nat) (a b c d e : Int) :
    lin (List.range 4) q u (tuple a b c d) e =
      q*e+(a*u 0+(b*u 1+(c*u 2+d*u 3))) := by
  rw [show List.range 4=[0,1,2,3] by decide]
  simp only [lin,dot,tuple,Int.add_zero]

theorem example_sparse (L : Nat) :
    Sparse (List.range 4) (222*L) L (exampleShifts L) := by
  have sm : ∀ j∈List.range 4, -1 ≤ tuple 1 (-1) 0 0 j ∧ tuple 1 (-1) 0 0 j ≤ 2 := by
    decide
  have e : lin (List.range 4) (222*L:Nat) (exampleShifts L) (tuple 1 (-1) 0 0) 0=0 := by
    rw [evaluate]
    simp only [exampleShifts,tuple]
    omega
  refine ⟨tuple 1 (-1) 0 0,0,sm,⟨0,by decide,by decide⟩,by omega,by omega,?_⟩
  rw [e,show weight (tuple 1 (-1) 0 0) (List.range 4) = 2 by decide]
  omega

theorem no_broad_rates (L : Nat) (q : Int) (v : Vec Nat) (n : q≠0) :
    ¬ Rates (List.range 4) (222*L) L (exampleShifts L) q v := by
  intro rate
  have step : ∀ a b c d e : Int,
      (∀ j∈List.range 4, -1 ≤ tuple a b c d j ∧ tuple a b c d j ≤ 2) →
      -2 ≤ 222*e+(a*69+(b*69+(c*189+d*212))) →
      222*e+(a*69+(b*69+(c*189+d*212))) ≤ 1 →
      q*e+(a*v 0+(b*v 1+(c*v 2+d*v 3)))=0 := by
    intro a b c d e small low high
    have eq : lin (List.range 4) (222*L:Nat) (exampleShifts L) (tuple a b c d) e =
        (222*e+(a*69+(b*69+(c*189+d*212))))*(L:Int) := by
      rw [evaluate]
      simp only [exampleShifts,tuple,Int.natCast_mul]
      grind only
    have hn : 0≤(L:Int) := by omega
    have u := rate (tuple a b c d) e small
      (by rw [eq]; exact Int.mul_le_mul_of_nonneg_right low hn)
      (by rw [eq]; simpa using Int.mul_le_mul_of_nonneg_right high hn)
    rwa [evaluate] at u
  have g0 := step 1 (-1) 0 0 0 (by decide) (by decide) (by decide)
  have g1 := step 1 2 (-1) 2 (-2) (by decide) (by decide) (by decide)
  have g2 := step 2 2 1 2 (-4) (by decide) (by decide) (by decide)
  have g3 := step 2 2 2 (-1) (-2) (by decide) (by decide) (by decide)
  have g4 := step (-1) (-1) 2 2 (-3) (by decide) (by decide) (by decide)
  omega

theorem numeric : onset 1 = 1170 ∧ onset 2 = 1404 ∧ onset 3 = 1404 ∧ onset 4 = 1638 := by
  decide

end Breakpoint.Sharper.Four
