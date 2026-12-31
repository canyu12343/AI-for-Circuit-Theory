import CyclicTight
import CyclicTightCone

/-! Small exact checks. Equality in a determinant estimate is not an
    obstruction to lifting or a lower bound for the first valid exponent. -/
namespace Breakpoint.Tight.Witness
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2200000

def det (A : List (List Int)) := minor
  (A.map (fun r (i : Nat) => r[i]?.getD 0)) (List.range A.length)

theorem rawFour : det
    [[2,2,2,2],
     [2,-2,2,-2],
     [2,2,-2,-2],
     [2,-2,-2,2]] = 256 := by decide

theorem boxFour : det
    [[-1,2,2,2],
     [2,-1,2,2],
     [2,2,-1,2],
     [2,2,2,-1]] = -135 := by decide

theorem boxFive : det
    [[2,-1,-1,2,2],
     [-1,2,-1,2,2],
     [-1,-1,2,2,2],
     [2,2,2,2,-1],
     [2,2,2,-1,2]] = -648 := by decide

theorem signFive : det
    [[1,-1,-1,1,1],
     [-1,1,-1,1,1],
     [-1,-1,1,1,1],
     [1,1,1,1,-1],
     [1,1,1,-1,1]] = -48 := by decide

theorem signSix : det
    [[1,1,1,1,1,1],
     [-1,1,-1,-1,1,1],
     [-1,-1,1,-1,1,1],
     [-1,-1,-1,1,1,1],
     [-1,1,1,1,1,-1],
     [-1,1,1,1,-1,1]] = -160 := by decide

theorem coneFive : det
    [[1,-1,0,0,0,0,0],
     [1,1,1,1,1,1,1],
     [0,-1,1,-1,-1,1,1],
     [0,-1,-1,1,-1,1,1],
     [0,-1,-1,-1,1,1,1],
     [0,-1,1,1,1,1,-1],
     [0,-1,1,1,1,-1,1]] = -208 := by decide

theorem onsets : onset 4 1 = 3240 ∧ onset 4 2 = 3888 ∧
    Breakpoint.onset 4 1 = 23040 ∧ Breakpoint.onset 4 2 = 26880 := by decide

end Breakpoint.Tight.Witness
