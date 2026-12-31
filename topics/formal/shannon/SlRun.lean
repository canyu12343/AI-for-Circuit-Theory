import SlWords

/- Evaluation by two stacks. A completed binary node is pushed both
   as a value and as a possible future reference. -/
namespace Shift.Count

variable {V : Type} (unit : V) (op : Nat → V → V → V) (b : Nat)

inductive Reach : List V → Prop where
  | empty : Reach []
  | step {xs : List V} {x y : V} {i : Nat} (prev : Reach xs)
      (hx : x ∈ unit :: xs) (hy : y ∈ unit :: xs) (hi : i < b) :
      Reach (op i x y :: xs)

abbrev State (V : Type) := List V × List V

def act (s : State V) (t : Token) : State V :=
  if t.1 then
    match s.2 with
    | y :: x :: xs => (op t.2 x y :: s.1, op t.2 x y :: xs)
    | _ => s
  else
    (s.1, ((unit :: s.1)[t.2]?.getD unit) :: s.2)

def run (w : List Token) (s : State V) := w.foldl (act unit op) s

theorem run_seq (u v : List Token) (s : State V) :
    run unit op (u ++ v) s = run unit op v (run unit op u s) :=
  List.foldl_append

structure Visit (src : List V) (z : V) (c d : List V) (n : Nat) (prog : List Token) : Prop where
  grows : c ⊆ d
  whereFrom : ∀ v ∈ d, v ∈ c ∨ v ∈ src
  clean : d.Nodup
  cost : d.length = c.length + n
  result : ∀ stack, run unit op prog (c,stack) = (d,z :: stack)
  tag : ∀ a, d.length < a → ∀ j k, ∀ trail ∈ words b a j k,
         prog ++ trail ∈ words b a (n+j) (n+1+k)

theorem cached {c xs : List V} {x : V} (cc : c.Nodup) (hc : x ∈ unit :: c) :
    ∃ prog, Visit unit op b xs x c c 0 prog := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hc
  refine ⟨[(false,i)],fun {_} h => h,fun _ h => Or.inl h,cc,rfl,?_,?_⟩
  · intro stack
    simp [run,act,List.getElem?_eq_getElem hi, eq]
  · intro a ha j k trail ht
    simp only [List.length_cons] at hi
    have h := pref_r (i := i) (by omega : i < a) ht
    simpa [Nat.add_comm] using h

end Shift.Count
