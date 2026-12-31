import FtGraph

/-!
Physical gates for positive, repeated-input, bounded-fan-in addition.
The circuit model and the deadline predicate are the same ones used in
the minimum-depth lower bound. Each new gate is explicitly constructed.
-/
namespace FanIn.Mixed
open FanIn.Tail

variable {g d n x y : Nat} {net out tail : Graph}

structure Extends (g : Nat) (net out : Graph) (n : Nat) : Prop where
  legal : Circuit g out
  keep : net ⊆ out
  cost : out.length = net.length + n

theorem Extends.refl (c : Circuit g net) : Extends g net net 0 :=
  ⟨c,fun _ h => h,by simp⟩

theorem Extends.thenDo {k : Nat} (e : Extends g net out n)
    (f : Extends g out tail k) : Extends g net tail (n+k) :=
  ⟨f.legal,fun _ h => f.keep (e.keep h),by rw [f.cost,e.cost,Nat.add_assoc]⟩

theorem Extends.saved (e : Extends g net out n) (h : Ready net d x) :
    Ready out d x := by
  rcases h with eq|⟨v,hv,eq,t⟩
  · exact Or.inl eq
  · exact Or.inr ⟨v,e.keep hv,eq,t⟩

/-- Append one paid sum of legal arity. -/
theorem new_sum (c : Circuit g net) (args : List Nat)
    (low : 2≤args.length) (high : args.length≤g)
    (haveAll : ∀ y∈args, Ready net d y) :
    ∃ out : Graph, Extends g net out 1 ∧ Ready out (d+1) args.sum := by
  let v : Gate := ⟨args.sum,d+1,args⟩
  have keep : net ⊆ v::net := fun _ h => List.mem_cons_of_mem _ h
  have saved (t z : Nat) (h : Ready net t z) : Ready (v::net) t z := by
    rcases h with eq|⟨u,hu,eq,tm⟩
    · exact .inl eq
    · exact .inr ⟨u,keep hu,eq,tm⟩
  refine ⟨v::net,⟨?_,keep,rfl⟩,.inr ⟨v,by simp,rfl,Nat.le_refl _⟩⟩
  intro w hw
  rcases List.mem_cons.mp hw with eq|old
  · subst w
    exact ⟨Nat.succ_pos _,low,high,rfl,fun y hy => saved _ _ (haveAll _ hy)⟩
  · obtain ⟨pos,lo,hi,eq,prior⟩ := c _ old
    exact ⟨pos,lo,hi,eq,fun y hy => saved _ _ (prior _ hy)⟩

/-- The main insertion is a single gate with g-1 copies of x and one y. -/
theorem insert_gate (hg : 2≤g) (c : Circuit g net)
    (hx : Ready net d x) (hy : Ready net d y) :
    ∃ out, Extends g net out 1 ∧ Ready out (d+1) ((g-1)*x+y) := by
  let l := y :: List.replicate (g-1) x
  have len : l.length=g := by simp [l]; omega
  have old : ∀ z∈l, Ready net d z := by
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · rwa [e]
    · rwa [(List.mem_replicate.mp e).2]
  have val : l.sum=(g-1)*x+y := by simp [l,List.sum_replicate_nat,Nat.add_comm]
  rw [←val]
  exact new_sum c l (by omega) (by omega) old

/-- Every intermediate power is the result of an actual paid gate,
except for exponent zero, which is the input. -/
theorem full_steps (hg : 2≤g) (c : Circuit g net)
    (hx : Ready net d x) (n : Nat) :
    ∃ out, Extends g net out n ∧
      ∀ j≤n, Ready out (d+j) (g^j*x) := by
  induction n with
  | zero =>
    refine ⟨net,.refl c,?_⟩
    intro j hj
    simpa [show j=0 by omega] using hx
  | succ n ih =>
    obtain ⟨mid,e,all⟩ := ih
    let l := List.replicate g (g^n*x)
    have len : l.length=g := List.length_replicate
    have old : ∀ y∈l, Ready mid (d+n) y := by
      intro y hy
      rw [(List.mem_replicate.mp hy).2]
      exact all n (Nat.le_refl _)
    obtain ⟨out,f,h⟩ := new_sum e.legal l (by omega) (by omega) old
    refine ⟨out,e.thenDo f,?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with eq|lt
    · subst j
      have sum : l.sum=g^(n+1)*x := by
        rw [Nat.pow_succ,Nat.mul_comm (g^n),Nat.mul_assoc]
        exact List.sum_replicate_nat
      rw [sum,Nat.add_assoc] at h
      exact h
    · exact f.saved (all j (by omega))

end FanIn.Mixed
