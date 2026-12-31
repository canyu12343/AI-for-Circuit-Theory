import CyclicSharperSparseFour

/-!
A small extreme-point check for two interior entries. The fourth
column stays symbolic, with an arbitrary positive integer scale.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

namespace TwoMark

structure Four where
  a : Int
  b : Int
  c : Int
  d : Int

def cof (x y z : Four) : Four :=
  let ab := x.a*y.b-x.b*y.a
  let ac := x.a*y.c-x.c*y.a
  let ad := x.a*y.d-x.d*y.a
  let bc := x.b*y.c-x.c*y.b
  let bd := x.b*y.d-x.d*y.b
  let cd := x.c*y.d-x.d*y.c
  ⟨bc*z.d-bd*z.c+cd*z.b, -(ac*z.d-ad*z.c+cd*z.a),
   ab*z.d-ad*z.b+bd*z.a, -(ab*z.c-ac*z.b+bc*z.a)⟩

def score (a : Int) := if a<0 then -a else 2*a

def cap (x y z : Four) : Bool :=
  let w := cof x y z
  decide (score w.a + score w.b + score w.c + score w.d ≤ 105 ∧
          score (-w.a) + score (-w.b) + score (-w.c) + score (-w.d) ≤ 105)

def ends : List Int := [-1,2]
def middle : List Int := [0,1]
def test (first second third fourth : List Int) (p : Four → Bool) :=
  first.all fun a => second.all fun b => third.all fun c => fourth.all fun d => p ⟨a,b,c,d⟩

def check (x : Four) (first second : List Int) := test first second ends ends
    (fun y => test ends ends ends ends (fun z => cap x y z))

def both (x : Four) := check x middle ends ∧ check x ends middle

private theorem test_0 : both ⟨0,-1,-1,-1⟩ := by constructor <;> decide +kernel
private theorem test_1 : both ⟨0,-1,-1,2⟩ := by constructor <;> decide +kernel
private theorem test_2 : both ⟨0,-1,2,-1⟩ := by constructor <;> decide +kernel
private theorem test_3 : both ⟨0,-1,2,2⟩ := by constructor <;> decide +kernel
private theorem test_4 : both ⟨0,2,-1,-1⟩ := by constructor <;> decide +kernel
private theorem test_5 : both ⟨0,2,-1,2⟩ := by constructor <;> decide +kernel
private theorem test_6 : both ⟨0,2,2,-1⟩ := by constructor <;> decide +kernel
private theorem test_7 : both ⟨0,2,2,2⟩ := by constructor <;> decide +kernel
private theorem test_8 : both ⟨1,-1,-1,-1⟩ := by constructor <;> decide +kernel
private theorem test_9 : both ⟨1,-1,-1,2⟩ := by constructor <;> decide +kernel
private theorem test_10 : both ⟨1,-1,2,-1⟩ := by constructor <;> decide +kernel
private theorem test_11 : both ⟨1,-1,2,2⟩ := by constructor <;> decide +kernel
private theorem test_12 : both ⟨1,2,-1,-1⟩ := by constructor <;> decide +kernel
private theorem test_13 : both ⟨1,2,-1,2⟩ := by constructor <;> decide +kernel
private theorem test_14 : both ⟨1,2,2,-1⟩ := by constructor <;> decide +kernel
private theorem test_15 : both ⟨1,2,2,2⟩ := by constructor <;> decide +kernel

theorem table (x : Four) (ok : x.a∈middle ∧ x.b∈ends ∧ x.c∈ends ∧ x.d∈ends) :
    both x := by
  obtain ⟨a,b,c,d⟩ := x
  simp only [middle,ends,List.mem_cons,List.not_mem_nil,or_false] at ok
  rcases ok with ⟨rfl|rfl,rfl|rfl,rfl|rfl,rfl|rfl⟩
  · exact test_0
  · exact test_1
  · exact test_2
  · exact test_3
  · exact test_4
  · exact test_5
  · exact test_6
  · exact test_7
  · exact test_8
  · exact test_9
  · exact test_10
  · exact test_11
  · exact test_12
  · exact test_13
  · exact test_14
  · exact test_15

end TwoMark
end Breakpoint.Sharper
