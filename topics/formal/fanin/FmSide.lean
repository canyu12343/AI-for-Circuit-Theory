import FmGate

/-! Exact reduction of lists of size 1 modulo g-1, plus paid translates. -/

namespace FanIn.Mixed
open FanIn.Tail
variable {g d n x : Nat} {net : Graph}

theorem collapse (hg : 2≤g) (c : Circuit g net) (args : List Nat)
    (len : args.length=(g-1)*n+1)
    (haveAll : ∀ y∈args, Ready net d y) :
    ∃ out, Extends g net out n ∧ Ready out (d+n) args.sum := by
  induction n generalizing net args d with
  | zero =>
    have one : args.length=1 := by simpa using len
    cases args with
    | nil => simp at one
    | cons a rest =>
      have emp : rest=[] := List.eq_nil_of_length_eq_zero (by simpa using one)
      subst rest
      exact ⟨net,.refl c,by simpa using haveAll a (by simp)⟩
  | succ n ih =>
    rw [Nat.mul_succ] at len
    let first := args.take g
    let last := args.drop g
    have eq : first++last=args := List.take_append_drop _ _
    have size : first.length=g := by
      simp only [first,List.length_take]
      omega
    have l : last.length=(g-1)*n := by
      have := congrArg List.length eq
      rw [List.length_append] at this
      omega
    have firstReady : ∀ y ∈ first, Ready net d y := by
      intro y hy
      apply haveAll
      rw [←eq]
      exact List.mem_append.mpr (.inl hy)
    obtain ⟨mid,e,h⟩ := new_sum c first (by omega) (by omega) firstReady
    have old : ∀ y ∈ first.sum :: last, Ready mid (d+1) y := by
      intro y hy
      rcases List.mem_cons.mp hy with et|rest
      · rwa [et]
      have mem : y∈args := eq ▸ List.mem_append.mpr (Or.inr rest : y∈first ∨ y∈last)
      exact (e.saved (haveAll _ mem)).later (by omega)
    obtain ⟨out,f,result⟩ := ih e.legal (first.sum::last) (by simp [l]) old
    rw [List.sum_cons,←List.sum_append,eq,show d+1+n=d+(n+1) by omega] at result
    rw [show n+1=1+n by omega]
    exact ⟨out,e.thenDo f,by simpa [Nat.add_comm 1 n] using result⟩

theorem translate (hg : 2≤g) (c : Circuit g net) (h : Ready net d x)
    (terms : List Nat) (haveAll : ∀ y∈terms, Ready net d y) :
    ∃ out, Extends g net out terms.length ∧ Ready out (d+terms.length) (x+terms.sum) := by
  induction terms with
  | nil => exact ⟨net,.refl c,by simpa using h⟩
  | cons a l ih =>
    obtain ⟨mid,e,hx⟩ := ih (fun y hy => haveAll _ (by simp [hy]))
    have ha := (e.saved (haveAll a (by simp))).later (Nat.le_add_right d l.length)
    have old : ∀ y ∈ [a,x+l.sum], Ready mid (d+l.length) y := by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact ha
      · exact hx
    obtain ⟨out,f,r⟩ := new_sum e.legal _ (by simp) (by simpa using hg) old
    refine ⟨out,e.thenDo f,?_⟩
    simp only [List.length_cons,List.sum_cons,List.sum_nil,Nat.add_zero] at r ⊢
    rw [Nat.add_assoc, Nat.add_left_comm a x] at r
    exact r

end FanIn.Mixed
