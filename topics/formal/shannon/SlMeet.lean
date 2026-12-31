import SlUpper
import SlTail

namespace Shift.Count

open Shift.Positive

def values (a : List Gate) : List Int := a.map (fun v => (v.val : Int))

theorem input_mem {a : List Gate} {x : Nat} (hx : Has a x) :
    (x : Int) ∈ (1:Int) :: values a := by
  rcases hx.2 with rfl|h
  · simp
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩)

theorem history {x : Nat} {a : List Gate} (h : Legal x a) : Hist (values a) := by
  induction h with
  | empty => exact .base
  | @step a g _ h1 h2 _ _ ih =>
    refine Hist.add ih (input_mem h1) (input_mem h2) false false 0 g.shift 0 ?_
    simp [Gate.val,scale,sign]

theorem realizes {x : Nat} {a : List Gate} (h : Legal x a) (hx : Has a x) :
    Makes a.length x := by
  refine ⟨values a,history h,by simp [values],(x:Int),input_mem hx,false,0,0,rfl⟩

theorem reachable {x : Nat} (hx : x%2 = 1) : ∃ g, Makes g x := by
  obtain ⟨a,h,ha,_⟩ := upper (w:=x) (b:=1) (L:=1) hx Nat.lt_two_pow_self
    (by decide) (by decide)
  exact ⟨_,realizes h ha⟩

theorem smallest {P : Nat → Prop} (h : ∃ g, P g) :
    ∃ g, P g ∧ ∀ c, P c → g ≤ c := by
  classical
  obtain ⟨g,hg⟩ := h
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases e : ∃ c, c < g ∧ P c
    · obtain ⟨c,hc,hp⟩ := e
      exact ih c hc hp
    · exact ⟨g,hg,fun c hp => Nat.le_of_not_lt fun hlt => e ⟨c,hlt,hp⟩⟩

noncomputable def optimum (x : Nat) :=
  if h : x%2 = 1 then Classical.choose (smallest (reachable h)) else 0

/-- All models between these two bounds have the same leading term.
    They may impose different rules on exact shifts and subtraction. -/
structure Between (cost : Nat → Nat) : Prop where
  feasible : ∀ x, x%2 = 1 → Makes (cost x) x
  usesPositive : ∀ x a, Legal x a → Has a x → cost x ≤ a.length

theorem opt_exact (x : Nat) (hx : x%2 = 1) :
    Makes (optimum x) x ∧ ∀ c, Makes c x → optimum x ≤ c := by
  unfold optimum
  rw [dite_eq_left hx]
  exact Classical.choose_spec (smallest (reachable hx))

theorem opt_between : Between optimum :=
  ⟨fun x hx => (opt_exact x hx).1,
   fun x _ h hx => (opt_exact x hx.1).2 _ (realizes h hx)⟩

end Shift.Count
