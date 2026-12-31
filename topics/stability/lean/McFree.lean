import Circuit

/- An arbitrary free bank; gates are the full symmetric primitive, without a shift cap. -/
namespace FreeCut
open Gap
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000

abbrev V := List Int

inductive Run (E : V) : V → Prop
  | start : Run E []
  | step {a b x : Int} {l : V} (prev : Run E l)
      (ha : a ∈ 1::E ∨ a ∈ l) (hb : b ∈ 1::E ∨ b ∈ l)
      (gate : Gate a b x) (pos : 0<x) (odd : IsOdd x) : Run E (x::l)

def Below (H : Int) (l : V) : Prop := ∀ x∈l, x<H
def Possible (T : V) (k : Nat) (H : Int) : Prop :=
  ∃ l, Circuit l ∧ Outputs T l ∧ l.length ≤ k ∧ Below H l
def Cost (T : V) (k : Nat) : Prop :=
  ∃ l, Circuit l ∧ Outputs T l ∧ l.length ≤ k

variable {E T l : V} {x H : Int}

theorem divide (E : V) (hx : x∈1::l) : x∈1::E ∨ x∈Extra E l := by
  rcases List.mem_cons.mp hx with m|m
  · exact Or.inl (List.mem_cons.mpr (.inl m))
  by_cases p:x∈E
  · exact Or.inl (List.mem_cons_of_mem _ p)
  exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true p⟩)

theorem strip (E : V) (ok : Circuit l) : Run E (Extra E l) := by
  induction ok with
  | root => exact .start
  | @push a b x l _ u v g p h ih =>
    by_cases m:x∈E
    · simpa [Extra,m] using ih
    simpa [Extra,m] using Run.step ih (divide E u) (divide E v) g p h

theorem cut (ok : Circuit l) (out : Outputs (T++E) l)
    (nd : (1::E).Nodup) (sep : ∀ t∈T, t∉1::E) :
    Run E (Extra E l) ∧ T ⊆ Extra E l ∧ E.length + (Extra E l).length ≤ l.length := by
  obtain ⟨a,b⟩ := List.nodup_cons.mp nd
  have o : Outputs E l := fun x h=>out x (List.mem_append.mpr (.inr h))
  exact ⟨strip E ok,fun x m => (divide E (out x (List.mem_append.mpr (.inl m)))).resolve_left (sep x m),
    count_extra b a o⟩

theorem subcap (E : V) (h : Below H l) : Below H (Extra E l) :=
   fun x m=>h x (List.mem_filter.mp m).1

theorem allTargets (nd : (1::T).Nodup) (out : Outputs T l) (short : l.length≤T.length) :
    l ⊆ T := by
  obtain ⟨a,b⟩ := List.nodup_cons.mp nd
  have n:=count_extra b a out
  intro x m
  by_cases t:x∈T
  · exact t
  have f:x∈Extra T l := List.mem_filter.mpr ⟨m,decide_eq_true t⟩
  have g:=List.length_pos_of_mem f
  omega

theorem two_mono {m n : Nat} (h : m≤n) : (2:Int)^m ≤ 2^n := by
  by_cases u:m=n
  · subst m;exact Int.le_refl _
  exact Int.le_of_lt (Int.pow_lt_pow_of_lt (a:=2) (by decide) (show m<n by omega))

#print axioms cut
#print axioms allTargets
end FreeCut
