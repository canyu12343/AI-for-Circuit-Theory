import SkGridGraph
import SkUpper

namespace Single
open Plus

/-- Any dyadic shift and either sign may occur on either input of each gate. -/
def Solves (t : List Nat) (D n : Nat) : Prop :=
  ∃ c : Circuit n, ∃ o ≤ n, c.value o = ds t ∧ c.level o ≤ D

/-- Matching construction by synchronous, positive, one-shift additions. -/
def Builds (t : List Nat) (D n : Nat) : Prop :=
  ∃ c : Circuit n, Synchronous c ∧ Ready c D (ds t)

theorem Builds.solves {t : List Nat} {D n : Nat} (h : Builds t D n) : Solves t D n := by
  rcases h with ⟨c,_,o,ho,d,e⟩
  exact ⟨c,o,ho,e,Nat.le_of_eq d⟩

namespace SimpleGraph
variable (G : SimpleGraph) {D n k : Nat} {vs : List Nat}

theorem depth_forced (le : 3*G.m ≤ 2^D) (c : Circuit n) {o : Nat}
    (out : o ≤ n) (eq : c.value o = ds (G.targets D)) :
    D ≤ c.level o :=
  c.minimum_depth out (G.spaced le) (G.length le) eq

/-- From any competitor at the depth limit extract a cover, preserving additive excess. -/
theorem decode (le : 3*G.m ≤ 2^D) (h : Solves (G.targets D) D n) :
    ∃ vs, G.Covers vs ∧ 2^D + vs.length ≤ 1 + G.m + n := by
  rcases h with ⟨c,o,ho,e,d⟩
  obtain ⟨_,w,cov,b⟩ := Board.cover_of_circuit (G.grid D).separates
    (G.spaced le) (G.length le) (G.good le).2 c ho d e
  rw [G.length le,G.count le] at b
  exact ⟨w,(G.covers_iff le).mp cov,b⟩

/-- Every cover produces a synchronous circuit of exactly the claimed size. -/
theorem encode (le : 3*G.m ≤ 2^D) (h : G.Covers vs) :
    ∃ n, 2^D + vs.length = 1 + G.m + n ∧ Builds (G.targets D) D n := by
  cases D with
  | zero => have := G.nonempty; simp at le; omega
  | succ k =>
    obtain ⟨n,b,a⟩ := Board.upper (G.slots le) (G.good le)
      (G.zero_mem le) (G.length le) ((G.covers_iff le).mpr h)
    rw [G.length le,G.count le] at b
    exact ⟨n,b,a⟩

def cap (G : SimpleGraph) (k : Nat) := 2^G.depth + k - (1+G.m)

/-- A K-cover exists iff at most N+K−m−1 paid gates suffice. -/
theorem reduction (k : Nat) :
    (∃ vs, G.Covers vs ∧ vs.length ≤ k) ↔
      ∃ n ≤ G.cap k, Solves (G.targets G.depth) G.depth n := by
  have le := G.depth_bounds.1
  have pos := G.nonempty
  unfold cap
  constructor
  · rintro ⟨w,cov,b⟩
    obtain ⟨n,c,out⟩ := G.encode le cov
    exact ⟨n,by omega,out.solves⟩
  · rintro ⟨n,b,h⟩
    obtain ⟨w,cov,p⟩ := G.decode le h
    exact ⟨w,cov,by omega⟩

theorem reduction_sync (k : Nat) :
    (∃ vs, G.Covers vs ∧ vs.length ≤ k) ↔
      ∃ n ≤ G.cap k, Builds (G.targets G.depth) G.depth n := by
  constructor
  · rintro ⟨w,cov,b⟩
    obtain ⟨n,c,out⟩ := G.encode G.depth_bounds.1 cov
    exact ⟨n,by unfold cap; omega,out⟩
  · rintro ⟨n,b,h⟩
    exact (G.reduction k).mpr ⟨n,b,h.solves⟩

theorem optimum (cov : G.Covers vs) (best : ∀ w, G.Covers w → vs.length ≤ w.length) :
    Builds (G.targets G.depth) G.depth (G.cap vs.length) ∧
      ∀ n, Solves (G.targets G.depth) G.depth n → G.cap vs.length ≤ n := by
  have le := G.depth_bounds.1
  unfold cap
  constructor
  · obtain ⟨n,h,p⟩ := G.encode le cov
    rw [h,Nat.add_comm (1 + G.m),Nat.add_sub_cancel]
    exact p
  · intro n h
    obtain ⟨w,ow,b⟩ := G.decode le h
    have := best w ow
    omega

#print axioms depth_forced
#print axioms decode
#print axioms encode
#print axioms reduction
#print axioms reduction_sync
#print axioms optimum
end SimpleGraph
end Single
