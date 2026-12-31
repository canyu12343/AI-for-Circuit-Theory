import SkUnfoldCircuit
namespace Single
namespace Plus
variable {n m j : Nat} {a b : Int} {c : Circuit n} {d : Circuit m}

/-- An actual one-shift, positive, exactly levelled implementation. -/
def Synchronous (c : Circuit n) : Prop :=
  ∀ i, i < n →
    (c.gate i).sx = true ∧ (c.gate i).sy = true ∧
    (c.gate i).q = 0 ∧ (c.gate i).r = 0 ∧
    c.level (c.gate i).x + 1 = c.level (i+1) ∧
    c.level (c.gate i).y + 1 = c.level (i+1)

def Ready (c : Circuit n) (j : Nat) (x : Int) : Prop :=
  ∃ i, i ≤ n ∧ c.level i = j ∧ c.value i = x

def Extends (c : Circuit n) (d : Circuit m) :=
  ∀ j x, Ready c j x → Ready d j x

theorem Extends.next {l : Nat} {e : Circuit l}
    (h : Extends c d) (k : Extends d e) : Extends c e :=
  fun i x a => k i x (h i x a)

theorem unit (c : Circuit n) : Ready c 0 1 :=
  ⟨0,Nat.zero_le _,c.level_zero,c.value_zero⟩

def input : Circuit 0 where
  value := fun _ => 1
  level := fun _ => 0
  gate := fun _ => ⟨0,0,true,true,0,0,0⟩
  value_zero := rfl
  level_zero := rfl
  left_index := by simp
  right_index := by simp
  left_level := by simp
  right_level := by simp
  sound := by simp

theorem start : Synchronous input := by simp [Synchronous]

theorem step (hc : Synchronous c) (ha : Ready c j a) (hb : Ready c j b) (p : Nat) :
    ∃ d : Circuit (n+1), Synchronous d ∧ Extends c d ∧ Ready d (j+1) (dot p * a + b) := by
  obtain ⟨x,hx,lx,vx⟩ := ha
  obtain ⟨y,hy,ly,vy⟩ := hb
  let val (i : Nat) := if i ≤ n then c.value i else dot p * a + b
  let lvl (i : Nat) := if i ≤ n then c.level i else j+1
  let ins (i : Nat) : Gate :=
    if i < n then c.gate i else ⟨x,y,true,true,p,0,0⟩
  have vold : ∀ i ≤ n, val i = c.value i := by intro i h; simp [val,h]
  have lold : ∀ i ≤ n, lvl i = c.level i := by intro i h; simp [lvl,h]
  have iold : ∀ i < n, ins i = c.gate i := by intro i h; simp [ins,h]
  have xok : ∀ i, i < n+1 → (ins i).x ≤ i := by
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with k | rfl
    · rw [iold i k]
      exact c.left_index i k
    · simpa [ins]
  have yok : ∀ i, i < n+1 → (ins i).y ≤ i := by
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with k | rfl
    · rw [iold i k]
      exact c.right_index i k
    · simpa [ins]
  have sync : ∀ i, i < n+1 →
      (ins i).sx = true ∧ (ins i).sy = true ∧ (ins i).q = 0 ∧ (ins i).r = 0 ∧
      lvl (ins i).x + 1 = lvl (i+1) ∧ lvl (ins i).y + 1 = lvl (i+1) := by
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with k | rfl
    · rw [lold (i+1) k,lold _ (Nat.le_trans (xok i h) (Nat.le_of_lt k)),
        lold _ (Nat.le_trans (yok i h) (Nat.le_of_lt k)), iold _ k]
      exact hc i k
    · simp [Nat.not_succ_le_self,lvl,ins,hx,hy,lx,ly]
  have sound : ∀ i, i < n+1 →
      (ins i).correct (val (ins i).x) (val (ins i).y) (val (i+1)) := by
    intro i h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with k | rfl
    · rw [vold (i+1) k,vold _ (Nat.le_trans (xok i h) (Nat.le_of_lt k)),
        vold _ (Nat.le_trans (yok i h) (Nat.le_of_lt k)), iold _ k]
      exact c.sound i k
    · simp [Nat.not_succ_le_self,ins,Gate.correct,val,hx,hy,vx,vy,Dyadic.sign,dot]
  have ll : ∀ i, i < n+1 → lvl (ins i).x < lvl (i+1) := by
    intro i h
    exact Nat.le_of_eq (sync i h).2.2.2.2.1
  have lr : ∀ i, i < n+1 → lvl (ins i).y < lvl (i+1) := by
    intro i h
    exact Nat.le_of_eq (sync i h).2.2.2.2.2
  let d : Circuit (n+1) := ⟨val,lvl,ins,
    (vold 0 (Nat.zero_le _)).trans c.value_zero,(lold 0 (Nat.zero_le _)).trans c.level_zero,
    xok,yok,ll,lr,sound⟩
  refine ⟨d,sync,?_,n+1,Nat.le_refl _,?_,?_⟩
  · rintro j z ⟨i,h,l,v⟩
    exact ⟨i,by omega,(lold i h).trans l,(vold i h).trans v⟩
  · simp [Nat.not_succ_le_self,d,lvl]
  · simp [Nat.not_succ_le_self,d,val]

#print axioms step
end Plus
end Single
