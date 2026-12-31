import Std

/-!
Ordinary addition circuits from 1. Gates have positive integral time
labels, a list of input values with repetitions, and the actual sum.
Every nonunit input has a producer at a strictly earlier time. Gates need
not be listed in time order, and need not have distinct values. A time
label may include idle time. The structural bounds count distinct values.
-/

namespace FanIn.Tail

structure Gate where
  value : Nat
  time : Nat
  args : List Nat

abbrev Graph := List Gate

/-- The source 1 is available at time zero. -/
def Ready (net : Graph) (d x : Nat) : Prop :=
  x=1 ∨ ∃ v ∈ net, v.value=x ∧ v.time ≤ d

/-- All dependencies are real inputs or earlier gate outputs. -/
def Circuit (g : Nat) (net : Graph) : Prop :=
  ∀ v ∈ net, 0 < v.time ∧ 2 ≤ v.args.length ∧ v.args.length ≤ g ∧
    v.args.sum = v.value ∧ ∀ y ∈ v.args, Ready net (v.time-1) y

def outputs (net : Graph) : List Nat := net.map Gate.value

/-- A list of genuinely different paid values no larger than the given
endpoint. The list is produced in the proof, without a distinctness
assumption on the circuit. -/
def Counted (net : Graph) (x n : Nat) : Prop :=
  ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ outputs net ∧
    (∀ v ∈ ys, 1 < v ∧ v ≤ x) ∧ ys.length = n

variable {net : Graph} {g x y d n : Nat}

theorem Ready.later (h : Ready net d x) (le : d ≤ n) : Ready net n x := by
  rcases h with e|⟨v,hv,e,t⟩
  · exact Or.inl e
  · exact Or.inr ⟨v,hv,e,Nat.le_trans t le⟩

theorem Ready.paid (h : Ready net d x) (hx : 1<x) : x ∈ outputs net := by
  rcases h with e|⟨v,hv,e,_⟩
  · omega
  · exact List.mem_map.mpr ⟨v,hv,e⟩

theorem Ready.parents (h : Ready net (d+1) x) (c : Circuit g net) (ne : x≠1) :
    ∃ args : List Nat, 2 ≤ args.length ∧ args.length ≤ g ∧
      args.sum=x ∧ ∀ y ∈ args, Ready net d y := by
  rcases h with e|⟨v,hv,e,t⟩
  · exact False.elim (ne e)
  · obtain ⟨_,lo,hi,eq,old⟩ := c v hv
    exact ⟨v.args,lo,hi,eq.trans e,fun a ha => (old a ha).later (by omega)⟩

theorem sum_cap (args : List Nat) {z : Nat} (cap : ∀ a ∈ args, a ≤ z) :
    args.sum ≤ args.length*z := by
  induction args with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun u hu => cap _ (by simp [hu])) (cap _ (by simp))

theorem Ready.capacity (h : Ready net d x) (hg : 2 ≤ g) (c : Circuit g net) :
    x ≤ g^d := by
  induction d generalizing x with
  | zero =>
    rcases h with e|⟨v,hv,_,t⟩
    · simp [e]
    · have := (c _ hv).1
      omega
  | succ d ih =>
    by_cases e : x=1
    · have := Nat.pow_pos (n:=d+1) (by omega : 0<g)
      omega
    obtain ⟨a,_,l,sum,old⟩ := h.parents c e
    rw [Nat.pow_succ,Nat.mul_comm,←sum]
    exact Nat.le_trans (sum_cap a (fun v hv => ih (old v hv))) (Nat.mul_le_mul_right _ l)

theorem Counted.empty (net : Graph) (x : Nat) : Counted net x 0 :=
  ⟨[],by simp,by simp,by simp,rfl⟩

theorem Counted.push (h : Counted net x n) (lt : x < y)
    (hy : 1<y) (mem : y ∈ outputs net) : Counted net y (n+1) := by
  obtain ⟨l,nd,s,cap,size⟩ := h
  refine ⟨y::l,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [size]⟩
  · intro hh
    have := (cap y hh).2
    omega
  · intro v hv
    rcases List.mem_cons.mp hv with e|e
    · exact e.symm ▸ mem
    · exact s e
  · intro v hv
    rcases List.mem_cons.mp hv with e|e
    · exact ⟨by omega,by omega⟩
    · exact ⟨(cap v e).1,Nat.le_of_lt (Nat.lt_of_le_of_lt (cap v e).2 lt)⟩

theorem Counted.cost (h : Counted net x n) : n ≤ net.length := by
  obtain ⟨l,nd,s,_,size⟩ := h
  have le := nd.length_le_of_subset s
  simpa [size,outputs] using le

theorem Counted.distinct (h : Counted net x n) :
    n ≤ (outputs net).eraseDups.length := by
  obtain ⟨l,nd,s,_,size⟩ := h
  rw [←size]
  apply nd.length_le_of_subset
  intro a ha
  exact List.mem_eraseDups.mpr (s ha)

end FanIn.Tail
