import FsFast

/-!
Sharpness mechanism for an old chain consisting of g-powers below
its endpoint. Before twice that endpoint, every non-star input must
be one of these old powers. Counting such inputs needs no gate model
outside the star rule.
-/
namespace FanIn.Star
variable {g n v u : Nat} {xs ys : List Nat}

def Atomic (g v : Nat) : Prop := ∃ i : Nat, v=g^i

private theorem peel (zs : List Nat) (all : ∀ v∈zs, Atomic g v) :
    ∃ m ts, zs.length=m+List.length ts ∧ zs.sum=m+g*ts.sum ∧
      ∀ u∈ts, Atomic g u := by
  induction zs with
  | nil => exact ⟨0,[],by simp⟩
  | cons z zs ih =>
    obtain ⟨m,ts,len,val,old⟩ := ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
    obtain ⟨i,eq⟩ := all z (List.mem_cons_self ..)
    subst z
    rw [List.length_cons,List.sum_cons]
    cases i with
    | zero =>
      rw [Nat.pow_zero]
      exact ⟨m+1,ts,by omega,by omega,old⟩
    | succ i =>
      refine ⟨m,g^i::ts,by rw [List.length_cons];omega,?_,?_⟩
      · rw [List.sum_cons,Nat.mul_add,Nat.pow_succ,Nat.mul_comm (g^i)]
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with e|mem
        · exact ⟨i,e⟩
        · exact old _ mem

/-- Every sum of g-powers representing 2g^n-1 has at least
n(g-1)+1 summands. Repeated powers are counted each time. -/
theorem ones_weight (hg : 2≤g) (zs : List Nat) (all : ∀ v∈zs, Atomic g v)
    (eq : zs.sum+1=2*g^n) : (g-1)*n+1≤zs.length := by
  induction n generalizing zs with
  | zero =>
    cases zs with
    | nil => simp at eq
    | cons _ _ => simp
  | succ n ih =>
    obtain ⟨m,ts,len,val,old⟩ := peel zs all
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (2*g^n),val] at eq
    have pos : 0<g := by omega
    have base : ts.sum<2*g^n := Nat.lt_of_mul_lt_mul_left (a:=g) (by omega)
    let extra := 2*g^n-ts.sum-1
    have id : ts.sum+extra+1=2*g^n := by unfold extra; omega
    have e : m+1=g*extra+g := by
      have h := congrArg (fun u => g*u) id
      simp only [Nat.mul_add,Nat.mul_one] at h
      omega
    let short := ts ++ List.replicate extra 1
    have term : ∀ u∈short, Atomic g u := by
      intro u hu
      rcases List.mem_append.mp hu with h|h
      · exact old _ h
      · exact ⟨0,by rw [(List.mem_replicate.mp h).2,Nat.pow_zero]⟩
    have smaller := ih short term (by simpa [short,List.sum_replicate_nat] using id)
    rw [show short.length=ts.length+extra by simp [short]] at smaller
    have le := Nat.mul_le_mul_right extra (show 1≤g from pos)
    rw [Nat.one_mul] at le
    rw [Nat.mul_succ]
    omega

end FanIn.Star
