import FsCollect

/-! Exact uniform additive range for extension in n star steps. -/
namespace FanIn.Star
variable {g m n V : Nat}

def powers (g : Nat) : Nat → List Nat
  | 0 => []
  | i+1 => g^(i+1)::powers g i

theorem powers_tip (g i : Nat) : (powers g i).headD 1=g^i := by
  cases i <;> simp [powers]

theorem powers_all (g i : Nat) : ∀ v∈1::powers g i, Atomic g v := by
  induction i with
  | zero =>
    intro v hv
    have e : v=1 := by simpa [powers] using hv
    exact ⟨0,by simp [e]⟩
  | succ i ih =>
    intro v hv
    rw [powers] at hv
    rcases List.mem_cons.mp hv with e|mem
    · exact ⟨0,by simp [e]⟩
    rcases List.mem_cons.mp mem with e|mem
    · exact ⟨i+1,e⟩
    · exact ih v (List.mem_cons_of_mem _ mem)

theorem powers_path (hg : 2≤g) (i : Nat) : Path g (powers g i) := by
  induction i with
  | zero => exact .unit
  | succ i ih =>
    let args := List.replicate (g-1) (g^i)
    have len : args.length=g-1 := List.length_replicate
    have old : ∀ v∈args, v∈1::powers g i := by
      intro v hv
      rw [(List.mem_replicate.mp hv).2,←powers_tip]
      exact current _
    have p := ih.step args (by omega) (by omega) old
    have val : (powers g i).headD 1+args.sum=g^(i+1) := by
      rw [powers_tip,show args.sum=(g-1)*g^i from List.sum_replicate_nat,
        Nat.add_comm,←Nat.succ_mul,show (g-1).succ=g by omega,Nat.pow_succ,Nat.mul_comm g]
    rw [val] at p
    exact p

/-- For every old star chain, all differences up to V, subject to
v<gY, must be reachable using at most n additional steps. -/
def IncrementBudget (g n V : Nat) : Prop :=
  ∀ (xs : List Nat) v, Path g xs → v≤V → v<g*xs.headD 1 →
    ∃ out, Made g xs out (xs.headD 1+v) n

theorem power_barrier (hg : 2≤g) (n : Nat) :
    ¬∃ out, Made g (powers g (n+1)) out (g^(n+1)+(2*g^n-1)) n := by
  rintro ⟨out,h⟩
  have base : Simple g (powers g (n+1)) := fun _ mem _ => powers_all _ _ _ mem
  have top := Nat.mul_le_mul_right (g^n) hg
  have pos : 0<g^n := Nat.pow_pos (by omega)
  rw [Nat.mul_comm g (g^n),←Nat.pow_succ,show n.succ=n+1 by rfl] at top
  refine obstruction hg base h ?_ ?_
  · rw [powers_tip]; omega
  · rw [powers_tip]

/-- Sharp endpoint 2g^n-2. The next integer difference can already
fail with the target strictly below twice the old endpoint. -/
theorem increments (hg : 2≤g) : IncrementBudget g n V ↔ V+1<2*g^n := by
  constructor
  · intro uniform
    apply Nat.lt_of_not_ge
    intro bad
    have top := Nat.mul_le_mul_right (g^n) hg
    rw [Nat.mul_comm g (g^n),←Nat.pow_succ,show n.succ=n+1 by rfl] at top
    have pos : 0<g^n := Nat.pow_pos (by omega)
    have grow := Nat.mul_le_mul_right (g^(n+1)) hg
    have step := uniform (powers g (n+1)) (2*g^n-1) (powers_path hg _)
      (by omega) (by rw [powers_tip];omega)
    rw [powers_tip] at step
    exact power_barrier hg n step
  · intro cap xs v path low gap
    exact path.advance hg gap (by omega)

end FanIn.Star
