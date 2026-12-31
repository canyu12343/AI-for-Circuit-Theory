import McGraphs

/- External finite-exclusion inputs appear in the types of all conditional theorems. -/
namespace ParitySeven
open Gap FreeCut
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000

variable {N t : Nat} {x y : Int}


/-- At even N, the excluded budget to be checked is four gates after
the bank. At odd N it is five. This definition uses unbounded shifts. -/
def Limit (N : Nat) : Nat := if N%2=0 then 5 else 6

def NoShorter (N : Nat) : Prop :=
  let x:=(2:Int)^N
  ∀ l, Run (bank x) l → T x∈l → Limit N ≤ l.length

theorem witness (h : 2≤N) :
    let x:=(2:Int)^N
    (1::targets x).Nodup ∧ (targets x).length=7 ∧
      ∃ l, Circuit l ∧ Outputs (targets x) l ∧ l.length=6+Limit N := by
  dsimp only
  refine ⟨distinct (two_mono h),rfl,?_⟩
  unfold Limit
  split
  next he =>
    let t:=N/2
    let y:=(2:Int)^t
    have u:1≤t := by unfold t; omega
    have g:(2:Int)^N=y^2 := by
      unfold y
      rw [← Int.pow_mul]
      congr 1
      unfold t;omega
    rw [g]
    refine ⟨_,fiveOK u (rfl : y=(2:Int)^t),?_,rfl⟩
    intro z m
    simp only [targets,five,List.mem_cons] at *
    grind
  next =>
    refine ⟨_,sixOK h rfl,?_,rfl⟩
    intro z m
    simp only [targets,six,List.mem_cons] at *
    grind

theorem lower (h : 2≤N) (s : NoShorter N)
    {l : V} (c : Circuit l) (o : Outputs (targets (2^N)) l) :
    6+Limit N≤l.length := by
  let x:=(2:Int)^N
  obtain ⟨m,d⟩:=List.nodup_cons.mp (witness h).1
  obtain ⟨g,b⟩:=List.nodup_cons.mp d
  have n:(1::bank x).Nodup :=
    List.nodup_cons.mpr ⟨fun a=>m (List.mem_cons_of_mem _ a),b⟩
  have sep:∀ z∈[T x], z∉1::bank x := by
    intro z v w
    have e:z=T x := List.mem_singleton.mp v
    subst z
    rcases List.mem_cons.mp w with u|u
    · exact m (List.mem_cons.mpr (.inl u.symm))
    exact g u
  obtain ⟨u,v,a⟩:=cut (T:=[T x]) c o n sep
  have k:=s _ u (v List.mem_cons_self)
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl 6) k) a

theorem exactCost (h : 2≤N) (s : NoShorter N) (k : Nat) :
    Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k := by
  obtain ⟨_,_,l,c,o,n⟩:=witness h
  have u:6+Limit N=(if N%2=0 then 11 else 12) := by
    unfold Limit;split <;> rfl
  rw [←u]
  constructor
  · rintro ⟨j,p,q,m⟩
    exact Nat.le_trans (lower h s p q) m
  exact fun v=>⟨_,c,o,by omega⟩

theorem alternating (h : 1348≤t) (s : ∀ n,2695<n→NoShorter n) (k : Nat) :
    (Cost (targets (2^(2*t))) k ↔ 11≤k) ∧ (Cost (targets (2^(2*t+1))) k ↔ 12≤k) := by
  rw [exactCost (N:=2*t) (by omega) (s _ (by omega)),
    exactCost (N:=2*t+1) (by omega) (s _ (by omega))]
  simp [show (2*t)%2=0 by omega,show (2*t+1)%2=1 by omega]

#print axioms witness
#print axioms lower
#print axioms exactCost
#print axioms alternating
end ParitySeven
