import Std

/-!
A circuit is listed in reverse topological order. Each operand denotes a
previously computed positive odd number, or the single free input 1.
There is no odd-part operation at a physical gate. The cap bounds every
stored number and, by positivity, also each of the two aligned operands.
-/
namespace Shift.Positive

structure Gate where
  low : Nat
  high : Nat
  shift : Nat
deriving Repr, DecidableEq

def Gate.val (g : Gate) : Nat := g.low + 2^g.shift * g.high

def Has (a : List Gate) (u : Nat) : Prop :=
  u % 2 = 1 ∧ (u = 1 ∨ u ∈ a.map Gate.val)

inductive Legal (cap : Nat) : List Gate → Prop where
  | empty : Legal cap []
  | step {a : List Gate} {g : Gate} (h : Legal cap a)
      (lo : Has a g.low) (hi : Has a g.high) (p : 0 < g.shift)
      (bounded : g.val ≤ cap) : Legal cap (g :: a)

theorem odd_join (u v p : Nat) (ho : u % 2 = 1) (hp : 0 < p) :
    (u + 2 ^ p * v) % 2 = 1 := by
  cases p with
  | zero => omega
  | succ p =>
    rw [Nat.pow_succ, Nat.mul_comm (2^p) 2, Nat.mul_assoc]
    omega

theorem Legal.gates {cap : Nat} {a : List Gate} (ha : Legal cap a) :
    ∀ g ∈ a, 0 < g.shift ∧ g.val % 2 = 1 ∧ g.val ≤ cap ∧ 2^g.shift*g.high ≤ cap := by
  induction ha with
  | empty => simp
  | @step a g ha h1 h2 hp hf ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact ⟨hp, odd_join _ _ _ h1.1 hp, hf, Nat.le_trans (Nat.le_add_left _ _) hf⟩
    · exact ih _ h

def Extend (a b : List Gate) : Prop := ∀ u, Has a u → Has b u

theorem Extend.refl (a : List Gate) : Extend a a := fun _ h => h

theorem Extend.trans {a b c : List Gate} (ab : Extend a b) (bc : Extend b c) :
    Extend a c := fun u h => bc u (ab u h)

theorem Extend.cons (a : List Gate) (g : Gate) : Extend a (g :: a) := by
  rintro u ⟨o,h|h⟩
  · exact ⟨o,Or.inl h⟩
  · exact ⟨o,Or.inr (List.mem_cons_of_mem _ h)⟩

theorem Has.unit (a : List Gate) : Has a 1 := ⟨rfl,Or.inl rfl⟩

theorem Has.head {a : List Gate} {g : Gate} (h : g.val % 2 = 1) :
    Has (g :: a) g.val := ⟨h,Or.inr (List.mem_cons_self ..)⟩

/-- The initial table is truncated at the target cap. -/
def Table (cap b : Nat) (a : List Gate) : Prop :=
  ∀ u, u % 2 = 1 → u < 2 ^ b → u ≤ cap → Has a u

theorem Table.mono {cap b : Nat} {a c : List Gate} (t : Table cap b a) (h : Extend a c) :
    Table cap b c := fun u ho hu hm => h u (t u ho hu hm)

private theorem odd_list (cap n : Nat) (hm : 2*n+1 ≤ cap) :
    ∃ a, Legal cap a ∧ a.length = n ∧ ∀ k ≤ n, Has a (2*k+1) := by
  induction n with
  | zero =>
    refine ⟨[], .empty, rfl, ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    exact Has.unit _
  | succ n ih =>
    obtain ⟨a,legal,len,known⟩ := ih (by omega)
    let g : Gate := ⟨2*n+1, 1, 1⟩
    have eq : g.val = 2*(n+1)+1 := by simp [g, Gate.val]; omega
    refine ⟨g::a, .step legal (known n (Nat.le_refl _)) (Has.unit _) (Nat.zero_lt_succ 0)
      (by rw [eq]; exact hm), by simp [len], ?_⟩
    intro k hk
    by_cases e : k = n+1
    · rw [e, ← eq]
      apply Has.head
      rw [eq]
      omega
    · exact Extend.cons a g _ (known k (by omega))

theorem initial {cap b : Nat} (hc : cap % 2 = 1) (hb : 0 < b) :
    ∃ a, Legal cap a ∧ 2*(a.length+1) ≤ 2^b ∧ Table cap b a := by
  have even : 2^b % 2 = 0 := by
    cases b with
    | zero => omega
    | succ b => rw [Nat.pow_succ]; omega
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  let n := min (cap / 2) (2^b / 2 - 1)
  obtain ⟨a,h,len,all⟩ := odd_list cap n (by unfold n; omega)
  refine ⟨a, h, by rw [len]; unfold n; omega, ?_⟩
  intro u ho hu hm
  have eu : 2*(u/2)+1 = u := by omega
  have hk : u/2 ≤ n := by unfold n; omega
  exact eu ▸ all _ hk

end Shift.Positive
