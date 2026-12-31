import FdStep

/-!
Strict growth of the number of distinct positive integers of minimum
addition-chain length n, for g ≥ 3. For g = 2 the comparison skips one
level. A block of k-1 nonzero residues is used for each older endpoint
and each integer from 1 through k-1 is also included.
-/

namespace FanIn.Count
variable {g n s x k j : Nat}

private def block (k x : Nat) : List Nat :=
  (List.range (k-1)).map fun j => x*k+(j+1)

private theorem mem_block : j ∈ block k x ↔
    ∃ a, 1 ≤ a ∧ a<k ∧ j=x*k+a := by
  rw [block,List.mem_map]
  constructor
  · rintro ⟨a,ha,e⟩
    rw [List.mem_range] at ha
    exact ⟨a+1,by omega,by omega,e.symm⟩
  · rintro ⟨a,ha,hk,e⟩
    exact ⟨a-1,List.mem_range.mpr (by omega),by omega⟩

private theorem all_len (xs : List Nat) (k : Nat) :
    (xs.flatMap (block k)).length = xs.length*(k-1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]
    simp [block]

private theorem separated {a b y : Nat} (hx : x<k) (hy : y<k)
    (eq : a*k+x = b*k+y) : a=b ∧ x=y := by
  have e : x=y := by
    have t := congrArg (· % k) eq
    rwa [Nat.mul_add_mod_of_lt hx,Nat.mul_add_mod_of_lt hy] at t
  rw [e] at eq
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0<k) (Nat.add_right_cancel eq),e⟩

private theorem nodup_blocks {xs : List Nat} (nd : xs.Nodup) (k : Nat) :
    (xs.flatMap (block k)).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    exact List.Pairwise.map _ (by intros; omega) List.nodup_range
  · apply List.Pairwise.imp _ nd
    intro a b ne x hx y hy eq
    obtain ⟨u,_,hu,e⟩ := mem_block.mp hx
    obtain ⟨v,_,hv,f⟩ := mem_block.mp hy
    exact ne (separated hu hv (e.symm.trans (eq.trans f))).1

/-- s counts the steps available before the last one. We can append
a multiplication by k to any endpoint at s. A nonzero digit from
1 to k-1 can be attached to an endpoint at n ≤ s when the arity
suffices in one step, or unconditionally if an extra step is available. -/
theorem blocks (hk : 2 ≤ k) (kg : k ≤ g) (hs : n ≤ s)
    (extra : k+(k-1) ≤ g ∨ n < s) :
    (b g n+1)*(k-1) ≤ d g (s+1) := by
  have hg : 2 ≤ g := by omega
  have z : (0::B g n).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,B_nodup _ _⟩
    intro h
    have := (endpoint_bounds hg ((mem_B hg).mp h)).1
    omega
  let multiples := (B g s).map (fun x => x*k)
  let digits := (0::B g n).flatMap (block k)
  have nd : (multiples ++ digits).Nodup := by
    refine List.nodup_append.mpr ⟨?_, nodup_blocks z k, ?_⟩
    · exact List.Pairwise.map _ (fun a b ne e =>
        ne (Nat.eq_of_mul_eq_mul_right (by omega : 0<k) e)) (B_nodup g s)
    intro x hx y hy eq
    obtain ⟨a,_,ex⟩ := List.mem_map.mp hx
    obtain ⟨b,_,ey⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,pu,hu,e⟩ := mem_block.mp ey
    have same := (separated (x:=0) (by omega : 0<k) hu (ex.trans (eq.trans e))).2
    omega
  have incl : multiples ++ digits ⊆ B g (s+1) := by
    intro x hx
    apply (mem_B hg).mpr
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact multiple ((mem_B hg).mp ha) hk kg
    · obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp h
      obtain ⟨u,pu,hu,rfl⟩ := mem_block.mp hx
      rw [List.mem_cons,mem_B hg] at ha
      exact positive_digit hk kg pu hu hs extra ha
  have le := nd.length_le_of_subset incl
  dsimp only [multiples,digits] at le
  rw [List.length_append,List.length_map,all_len,List.length_cons] at le
  change b g s + (b g n+1)*(k-1) ≤ b g (s+1) at le
  rw [← growth hg] at le
  exact Nat.le_of_add_le_add_left le

theorem one_step (hg : 3 ≤ g) (n : Nat) :
    b g n+1 ≤ d g (n+1) ∧ d g n < d g (n+1) := by
  have h := blocks (k:=2) (by omega) (by omega : 2 ≤ g) (Nat.le_refl n)
    (Or.inl (by omega))
  have := d_le_b (by omega : 2 ≤ g) n
  omega

theorem two_step (hg : 2 ≤ g) (n : Nat) :
    b g n+1 ≤ d g (n+2) ∧ d g n < d g (n+2) := by
  have h := blocks (k:=2) (by omega) hg (show n ≤ n+1 by omega)
    (Or.inr (by omega))
  change (b g n+1)*1 ≤ d g (n+2) at h
  have := d_le_b hg n
  omega

theorem binary (n : Nat) : b 2 n+1 ≤ d 2 (n+2) ∧ d 2 n < d 2 (n+2) :=
  two_step (by omega) n

/-- A larger multiplier is available for larger arities. -/
theorem arity (hg : 3 ≤ g) (n : Nat) :
    (b g n+1)*((g-1)/2) ≤ d g (n+1) ∧ (b g n+1)*(g-1) ≤ d g (n+2) := by
  constructor
  · rw [show (g-1)/2=(g+1)/2-1 by omega]
    exact blocks (k:=(g+1)/2) (by omega) (by omega) (Nat.le_refl n) (Or.inl (by omega))
  · exact blocks (k:=g) (by omega) (Nat.le_refl _) (by omega) (Or.inr (by omega))

#print axioms mem_B
#print axioms mem_D
#print axioms growth
#print axioms one_step
#print axioms binary
#print axioms arity

end FanIn.Count
