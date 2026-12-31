import FtActual

namespace Fixed.Ratios
open Four

private theorem extend {α : Type} [Nonempty α] {m : Nat}
    {P : Nat → α → Prop} (h : ∀ i < m, ∃ a, P i a) :
    ∃ f : Nat → α, ∀ i < m, P i (f i) := by
  classical
  have : ∀ i, ∃ a, i < m → P i a := by
    intro i
    by_cases e : i<m
    · obtain ⟨a,ha⟩ := h i e
      exact ⟨a,fun _ => ha⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty α),fun p => (e p).elim⟩
  exact Classical.axiomOfChoice this

namespace ArrayData
variable {B : Book} {S : Addresses} {d : List Int} {m : Nat} (L : ArrayData B d m)

def other (i : Nat) := if i%2=0 then L.c else L.b
def firstName (i : Nat) := if i%2=0 then L.b else L.c

theorem single (i : Nat) : Dyadic (if i%2 = 0 then L.C else L.Bv)
    (weight (B.words (L.other i))) ∧ L.a ≠ L.other i := by
  unfold other
  split
  · exact ⟨L.smallC,L.ac⟩
  · exact ⟨L.smallB,L.ab⟩

theorem traceX :
    ∃ f : Nat → Pair, f 0 = L.u ∧
      (∀ i < m, (f (i+1)).edge L.a (L.other i)) ∧
      ∀ i ≤ m, Decode B (f i) (L.X i) := by
  have tmp : ∀ i < m, ∃ e, Decode B ⟨L.a,L.other i,e⟩ (L.X (i+1)) := by
    intro i hi
    exact (L.xgate i hi).decode L.smallA (L.single i).1 (L.single i).2
  obtain ⟨r,hr⟩ := extend tmp
  refine ⟨(fun | 0 => L.u | i+1 => ⟨L.a,L.other i,r i⟩),rfl,?_,?_⟩
  · exact fun _ _ => .inl ⟨rfl,rfl⟩
  · intro i hi
    cases i with
    | zero => rw [L.init]; exact L.pairU
    | succ i => exact hr i hi

theorem traceY :
    ∃ f : Nat → Int, ∀ i < m, Decode B ⟨L.a,L.other i,f i⟩ (L.Y i) := by
  apply extend (P:=fun i a => Decode B ⟨L.a,L.other i,a⟩ (L.Y i))
  intro i hi
  exact (L.ygate i hi).decode L.smallA (L.single i).1 (L.single i).2

theorem traceZ :
    ∃ f : Nat → Int, ∀ i < m, Decode B ⟨L.firstName i,L.other i,f i⟩ (L.Z i) := by
  apply extend (P:=fun i a => Decode B ⟨L.firstName i,L.other i,a⟩ (L.Z i))
  intro i hi
  have q : Dyadic (if i%2 = 0 then L.Bv else L.C) (weight (B.words (L.firstName i))) ∧
      L.firstName i ≠ L.other i := by
    unfold firstName other
    split
    · exact ⟨L.smallB,L.bc⟩
    · exact ⟨L.smallC,L.bc.symm⟩
  exact (L.zgate i hi).decode q.1 (L.single i).1 q.2

end ArrayData
end Fixed.Ratios
