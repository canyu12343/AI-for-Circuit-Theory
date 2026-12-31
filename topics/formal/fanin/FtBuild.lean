import FtTight

/-!
Explicit realizations for the finite sharpness examples.
The powers are generated one gate per level. Near powers are
computed in parallel using a second sequence of sums.
-/

namespace FanIn.Tail
variable {g x d n a : Nat} {net : Graph}

theorem Ready.extend (h : Ready net d x) (v : Gate) : Ready (v::net) d x := by
  rcases h with e|⟨z,hz,e,t⟩
  · exact .inl e
  · exact .inr ⟨z,by simp [hz],e,t⟩

private theorem append_gate (c : Circuit g net) (args : List Nat)
    (lo : 2≤args.length) (hi : args.length≤g)
    (pred : ∀ y ∈ args, Ready net d y)
    (eq : args.sum=x) :
    ∃ v : Gate, Circuit g (v::net) ∧ Ready (v::net) (d+1) x := by
  let v : Gate := ⟨x,d+1,args⟩
  refine ⟨v,?_,.inr ⟨v,by simp,rfl,Nat.le_refl _⟩⟩
  intro w hw
  rcases List.mem_cons.mp hw with e|e
  · subst w
    exact ⟨Nat.succ_pos _,lo,hi,eq,fun y hy => (pred y hy).extend _⟩
  · obtain ⟨pos,low,high,sum,old⟩ := c w e
    exact ⟨pos,low,high,sum,fun y hy => (old y hy).extend _⟩

private theorem append_power (hg : 2≤g) (c : Circuit g net) (h : Ready net d x) :
    ∃ v : Gate, Circuit g (v::net) ∧ Ready (v::net) (d+1) (x*g) := by
  refine append_gate c (List.replicate g x) (by simp [hg]) (by simp) ?_ ?_
  · intro y hy
    rwa [(List.mem_replicate.mp hy).2]
  · rw [List.sum_replicate_nat,Nat.mul_comm]

def Realizes (g d x n : Nat) : Prop :=
  ∃ net : Graph, Circuit g net ∧ Ready net d x ∧ net.length=n

theorem Realizes.scale (h : Realizes g d x n) (hg : 2≤g) (t : Nat) :
    Realizes g (d+t) (x*g^t) (n+t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    obtain ⟨xs,c,ok,sz⟩ := ih
    obtain ⟨v,run,hv⟩ := append_power hg c ok
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact ⟨_,run,hv,by simp [sz,Nat.add_assoc]⟩

/-- Simultaneously reach g^m by level m and g^(m+1)-a by the next
level. Deficit g-1 uses the unit directly in the first level. -/
theorem build_digit (hg : 2 ≤ g) (_ha : 1 ≤ a) (ag : a < g) (m : Nat) :
    ∃ net : Graph, Circuit g net ∧ Ready net m (g^m) ∧
      Ready net (m+1) (g^(m+1)-a) ∧
      net.length=2*m+(if a=g-1 then 0 else 1) := by
  induction m with
  | zero =>
    have c : Circuit g [] := by intro z hz; simp at hz
    by_cases e : a=g-1
    · exact ⟨[],c,.inl (by simp),.inl (by simp;omega),by simp [e]⟩
    · have lo : 2 ≤ g-a := by omega
      obtain ⟨v,run,ok⟩ := append_gate (d:=0) (x:=g-a) c (List.replicate (g-a) 1)
        (by simp [lo]) (by simp) (by
          intro y hy
          exact .inl (List.mem_replicate.mp hy).2)
        (by rw [List.sum_replicate_nat,Nat.mul_one])
      refine ⟨_,run,.inl (by simp),?_,by simp [e]⟩
      simpa using ok
  | succ m ih =>
    obtain ⟨xs,c,full,deficit,len⟩ := ih
    obtain ⟨v,run,power⟩ := append_power hg c full
    rw [←Nat.pow_succ] at power
    let args := (g^(m+1)-a)::List.replicate (g-1) (g^(m+1))
    have count : args.length=g := by simp [args]; omega
    have ok : ∀ y ∈ args, Ready (v::xs) (m+1) y := by
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · rw [e]
        exact deficit.extend _
      · rw [(List.mem_replicate.mp e).2]
        exact power
    have val : args.sum=g^(m+1+1)-a := by
      have cap : g≤g^(m+1) := by
        simpa using (Nat.pow_le_pow_right (by omega : 0<g) (show 1 ≤ m+1 by omega))
      rw [step_power hg (m+1)]
      dsimp only [args]
      rw [List.sum_cons,List.sum_replicate_nat]
      omega
    obtain ⟨w,run',def'⟩ := append_gate run args (by omega) (by omega) ok val
    refine ⟨_,run',power.extend _,def',?_⟩
    rw [List.length_cons,List.length_cons,len]
    omega

theorem reach_digit (hg : 2 ≤ g) (ha : 1 ≤ a) (ag : a<g) (m t : Nat) :
    Realizes g (m+1+t) (g^(m+1+t)-a*g^t)
      (2*m+t+(if a=g-1 then 0 else 1)) := by
  obtain ⟨xs,c,_,deficit,len⟩ := build_digit hg ha ag m
  have h : Realizes g (m+1) (g^(m+1)-a) (2*m+(if a=g-1 then 0 else 1)) :=
    ⟨xs,c,deficit,len⟩
  have r := h.scale hg t
  rw [Nat.sub_mul,←Nat.pow_add] at r
  rwa [Nat.add_right_comm (2*m) t]

end FanIn.Tail
