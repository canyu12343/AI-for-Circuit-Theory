import FrPath

/-!
Finite lower bound for the number of different integers in one radix-g
bin attained by strictly increasing addition chains with repetition.
-/
namespace FanIn.Separation

variable {g h m r p q k : Nat}

def population (g h p q k : Nat) : List Nat :=
  (orders q p).map (fun xs => render g h p k (arrange xs))

/-- Integral encoding of p = floor(r/log_g(g/(g-1))). -/
def rounded (g r p : Nat) : Prop :=
  g^p ≤ (g-1)^p * g^r ∧ (g-1)^(p+1) * g^r < g^(p+1)

private theorem envelope (hg : 3 ≤ g) (budget : h+p=m+r)
    (cutoff : rounded g r p) :
    g^m ≤ g^h*(g-1)^p ∧ g^h*(g-1)^(p+1) < g^(m+1) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=p) (by omega : 0<g))
    apply Nat.le_trans (Nat.mul_le_mul_left _ cutoff.1)
    apply Nat.le_of_eq
    calc
      g^m*((g-1)^p*g^r) = (g^m*g^r)*(g-1)^p := by ac_rfl
      _ = (g^h*g^p)*(g-1)^p := by rw [← Nat.pow_add, ← Nat.pow_add, budget]
      _ = _ := by ac_rfl
  · have t := Nat.mul_lt_mul_of_pos_left cutoff.2 (Nat.pow_pos (n:=h) (by omega : 0<g))
    rw [← Nat.mul_assoc, ← Nat.pow_add, show h+(p+1)=(m+1)+r by omega, Nat.pow_add g (m+1) r] at t
    exact Nat.lt_of_mul_lt_mul_right t

theorem realize (hg : 3 ≤ g) (budget : h+p=m+r)
    (cutoff : rounded g r p) (room : q+k*(p-1) ≤ h)
    {xs : Code} (inlist : xs ∈ orders q p) :
    let v := render g h p k (arrange xs)
    g^m ≤ v ∧ v < g^(m+1) ∧ Builds g v (m+r) := by
  obtain ⟨labels,len,small⟩ := fields inlist
  obtain ⟨ep,below,mass_eq⟩ := placement g k 0 (arrange xs) (fun z hz => (small z hz).2)
  rw [len, Nat.zero_add] at below
  rw [Nat.pow_zero, Nat.one_mul] at mass_eq
  obtain ⟨xs',ctx,size⟩ := warm hg h
  obtain ⟨zs,z,sz,cap⟩ := run hg ctx _ (ep.symm ▸ labels :
    ((place k 0 (arrange xs)).map Prod.fst).Perm (List.range p))
    (fun a ha => Nat.lt_of_lt_of_le (below a ha) room)
  rw [mass_eq] at z cap
  obtain ⟨a,b⟩ := envelope hg budget cutoff
  dsimp only [render]
  refine ⟨Nat.le_trans a (Nat.le_add_right _ _),?_,?_⟩
  · have twice : (g^h+g^h)*(g-1)^p ≤ g^h*(g-1)^(p+1) := by
      rw [Nat.pow_succ, Nat.mul_comm ((g-1)^p), ← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      have := Nat.mul_le_mul_left (g^h) (show 2 ≤ g-1 by omega)
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans cap twice)) b
  · have w := cut z.chain z.last
    rwa [sz,size,budget] at w

/-- Every label has q independent choices, including ties. Their
offsets are sorted, then a gap of k is inserted at each adjacency.
The constant g^(2g) avoids any primality hypothesis on g. -/
theorem count (hg : 3 ≤ g) (budget : h+p=m+r)
    (cutoff : rounded g r p) (room : q+k*(p-1) ≤ h)
    (space : g^(2*g)*p ≤ g^k) (hk : 0 < k) :
    let xs := population g h p q k
    xs.Nodup ∧ xs.length = q^p ∧
      ∀ x ∈ xs, g^m ≤ x ∧ x < g^(m+1) ∧ Builds g x (m+r) := by
  dsimp only [population]
  refine ⟨nodup_image (orders_unique _ _) (render_eq hg space hk h), ?_, ?_⟩
  · rw [List.length_map, orders_size]
  · intro x hx
    obtain ⟨xs,hc,rfl⟩ := List.mem_map.mp hx
    exact realize hg budget cutoff room hc

/-- With t = ceil(log_g p), the parenthesized expression is a
positive fraction of m throughout any fixed subcritical window.
The positive-part convention for subtraction makes the statement
valid without any room assumptions. -/
theorem finite_bound (hg : 3 ≤ g) (cutoff : rounded g r p)
    (t : Nat) (ht : p ≤ g^t) (m : Nat) :
    ∃ xs : List Nat, xs.Nodup ∧
      xs.length = (m+r-p-(2*g+t)*(p-1))^p ∧
      ∀ x ∈ xs, g^m ≤ x ∧ x < g^(m+1) ∧ Builds g x (m+r) := by
  let k := 2*g+t
  let h := m+r-p
  by_cases hr : p+k*(p-1) ≤ m+r
  · have budget : h+p=m+r := by dsimp [h]; omega
    have slots : h-k*(p-1)+k*(p-1) ≤ h := by omega
    have space : g^(2*g)*p ≤ g^k := by
      dsimp [k]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left _ ht
    exact ⟨_, count hg budget cutoff slots space (by dsimp [k]; omega)⟩
  · have pp : p ≠ 0 := by
      intro zero
      simp [zero] at hr
    have no : m+r-p-k*(p-1) = 0 := by omega
    refine ⟨[], by simp, ?_, by simp⟩
    rw [show 2*g+t=k by rfl, no, Nat.zero_pow (Nat.pos_of_ne_zero pp), List.length_nil]

#print axioms gap_product
#print axioms recover
#print axioms count
#print axioms finite_bound

end FanIn.Separation
