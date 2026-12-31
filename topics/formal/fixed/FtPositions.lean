import FtPalette
namespace Fixed.Probes
open Four.Power Ratios Assignment

def smallSlot (m : Nat) (i : Fin 3) : Assignment.Slot m := ⟨i.val,by omega⟩
def pairSlot (m : Nat) (i : Fin 3) : Assignment.Slot m := ⟨i.val+3,by omega⟩
def markSlot (m : Nat) : Assignment.Slot m := ⟨6,by omega⟩
def lastSlot {m : Nat} (i : Fin m) (j : Fin 3) : Assignment.Slot m :=
  ⟨7+3*i.val+j.val,by omega⟩

variable {m : Nat}
def Observed.lit (O : Observed m) (i : Axis) := O.inspected (smallSlot m i)
def Observed.two (O : Observed m) (i : Axis) := O.inspected (pairSlot m i)
def Observed.pin (O : Observed m) := O.inspected (markSlot m)

theorem Observed.types (O : Observed m) :
    (∃ a : Axis → Axis, Function.Injective a ∧
      ∀ i, Dyadic (O.lit i) (weight (book.words (a i)))) ∧
    (∃ b : Axis → Axis, Function.Injective b ∧
      ∀ i, Decode book (pair (b i)) (O.two i)) ∧
    (∀ i : Assignment.Slot m, 6 ≤ i.val → Dyadic (O.inspected i) (weight D)) := by
  obtain ⟨_,f,inj,h⟩ := O.recover
  have base (i : Assignment.Slot m) : Dyadic (O.inspected i) (name (f i).val).total := by
    obtain ⟨_,s,t,hst⟩ := h i
    exact dyadicValue hst
  have h1 (i : Axis) : (f (smallSlot m i)).val < 3 := by
    have one := (h (smallSlot m i)).1
    simp only [need,smallSlot] at one ⊢
    grind
  have h2 (i : Axis) : 3 ≤ (f (pairSlot m i)).val ∧ (f (pairSlot m i)).val < 6 := by
    have one := (h (pairSlot m i)).1
    simp only [need,pairSlot] at one ⊢
    grind
  refine ⟨⟨fun i => ⟨_,h1 i⟩,?_,?_⟩,
    ⟨fun i => ⟨(f (pairSlot m i)).val-3, by have := h2 i;omega⟩,?_,?_⟩,?_⟩
  · intro i j e
    have g := inj (show f (smallSlot m i)=f (smallSlot m j) from Fin.ext (congrArg (@Fin.val 3) e))
    exact Fin.ext (congrArg (@Fin.val (3*m+7)) g)
  · intro i
    rw [←nameAt]
    exact base _
  · intro i j e
    have f1 := h2 i
    have f2 := h2 j
    have g : (f (pairSlot m i)).val-3 = (f (pairSlot m j)).val-3 := congrArg Fin.val e
    have eq := inj (show f (pairSlot m i)=f (pairSlot m j) from Fin.ext (by omega))
    have : i.val+3=j.val+3 := congrArg Fin.val eq
    exact Fin.ext (by omega)
  · intro i
    apply decodePair
    have g := (h2 i).1
    change Dyadic _ (name ((f (pairSlot m i)).val-3+3)).total
    rw [Nat.sub_add_cancel g]
    exact base _
  · intro i hi
    have g := (h i).1
    have h6 : 6 ≤ (f i).val := by unfold need at g; grind
    have hD : name (f i).val = .d := by unfold name;grind
    have x := base i
    rw [hD] at x
    exact x

end Fixed.Probes
