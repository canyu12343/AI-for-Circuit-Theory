import Circuit
namespace Safe
open Gap

/-- Relative shift on the first operand, with any chosen admissible set. -/
def Shift (allowed : Nat → Prop) (x y z : Int) := ∃ q : Nat, 1 ≤ q ∧ allowed q ∧
  (2^q*x=y+z ∨ 2^q*x=y-z ∨ 2^q*x=z-y)

def CapGate (s : Nat) (right : Nat → Prop) (a b t : Int) :=
  Shift (·≤s) a b t ∨ Shift (·≤s) b a t ∨ Shift right t a b

/-- The two input shifts use the same cap. Exact output shifts obey 'right'. -/
inductive Capped (s : Nat) (right : Nat → Prop) : List Int → Prop
  | root : Capped s right []
  | push {a b x : Int} {xs : List Int} :
      Capped s right xs → a∈1::xs → b∈1::xs → CapGate s right a b x →
      0<x → IsOdd x → Capped s right (x::xs)

variable {s s' : Nat} {f g : Nat → Prop} {l S : List Int} {a b x : Int}

theorem Shift.sc (h : Shift f a b x) : Sc a b x := by
  obtain ⟨q,lq,_,e⟩ := h
  exact ⟨q,lq,e⟩
theorem Shift.mono (h : Shift f a b x) (le : ∀ q, f q → g q) : Shift g a b x := by
  obtain ⟨q,lq,adm,e⟩ := h
  exact ⟨q,lq,le q adm,e⟩

theorem CapGate.gate (h : CapGate s f a b x) : Gate a b x := by
  rcases h with t|t|t
  · exact .inl t.sc
  · exact .inr (.inl t.sc)
  · exact .inr (.inr t.sc)
theorem CapGate.mono (h : CapGate s f a b x) (le : s≤s')
    (sub : ∀ q, f q → g q) : CapGate s' g a b x := by
  rcases h with t|t|t
  · exact .inl (t.mono (fun _ p => Nat.le_trans p le))
  · exact .inr (.inl (t.mono (fun _ p => Nat.le_trans p le)))
  · exact .inr (.inr (t.mono sub))

theorem Capped.circuit (c : Capped s f l) : Circuit l := by
  induction c with
  | root => exact .root
  | push _ ma mb h p o ih => exact .push ih ma mb h.gate p o
theorem Capped.mono (c : Capped s f l) (le : s≤s') (sub : ∀ q, f q → g q) :
    Capped s' g l := by
  induction c with
  | root => exact .root
  | push _ ma mb h p o ih => exact .push ih ma mb (h.mono le sub) p o

theorem Capped.outside (c : Capped s f l) (one : 1∈S) (miss : ¬l⊆S) :
    ∃ x ∈ l, x∉S ∧ ∃ a ∈ S, ∃ b ∈ S, CapGate s f a b x := by
  induction c with
  | root => exact (miss (by simp)).elim
  | @push a b z xs _ ha hb e _ _ ih =>
    by_cases sub : xs⊆S
    · have ne : z∉S := fun h => miss (List.cons_subset.mpr ⟨h,sub⟩)
      have inc : 1::xs⊆S := List.cons_subset.mpr ⟨one,sub⟩
      exact ⟨z,List.mem_cons_self,ne,a,inc ha,b,inc hb,e⟩
    · obtain ⟨v,hv,ov,bv⟩ := ih sub
      exact ⟨v,List.mem_cons_of_mem _ hv,ov,bv⟩

def Feasible (T : List Int) (W k : Nat) := ∃ l, Circuit l ∧ Outputs T l ∧ Fits W l ∧ l.length≤k
def FeasibleWith (T : List Int) (W s : Nat) (right : Nat → Prop) (k : Nat) :=
  ∃ l, Capped s right l ∧ Outputs T l ∧ Fits W l ∧ l.length≤k

end Safe
