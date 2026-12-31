import FcChain
import FrPayload

/-! A concrete chain from the unit.  Every registered power is paid for. -/
namespace FanIn.Separation

variable {g h V p : Nat} {xs : List Nat}

structure Reservoir (g h V : Nat) (xs : List Nat) : Prop where
  chain : Chain g xs
  power : ∀ i, i ≤ h → g^i ∈ 1 :: xs
  last : V ∈ 1 :: xs
  large : ∀ u ∈ 1 :: xs, u ≤ V

private theorem grows {a : Nat} (ha : 2 ≤ a) (pos : 1 ≤ V) : V < a*V := by
  have := Nat.mul_le_mul_right V ha
  omega

private theorem keep {u v : Nat} (hu : u ∈ 1 :: xs) : u ∈ 1 :: v :: xs := by
  simp only [List.mem_cons] at hu ⊢
  grind

theorem warm (hg : 3 ≤ g) (h : Nat) :
    ∃ xs, Reservoir g h (g^h) xs ∧ xs.length = h := by
  induction h with
  | zero =>
    refine ⟨[], ⟨.base, ?_, by simp, ?_⟩, rfl⟩
    · intro i hi
      simp [Nat.eq_zero_of_le_zero hi]
    · simp
  | succ h ih =>
    obtain ⟨xs,ctx,l⟩ := ih
    have strict : g^h < g^(h+1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have old : ∀ u ∈ 1 :: xs, u < g^(h+1) :=
      fun u hu => Nat.lt_of_le_of_lt (ctx.large u hu) strict
    refine ⟨g^(h+1)::xs, ⟨?_, ?_, by simp, ?_⟩, by simp [l]⟩
    · refine Chain.step ctx.chain old (List.replicate g (g^h)) (by simp; omega) (by simp) ?_ ?_
      · intro u hu
        rw [(List.mem_replicate.mp hu).2]
        exact ctx.last
      · rw [List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]
    · intro i hi
      rcases Nat.eq_or_lt_of_le hi with e|e
      · simp [e]
      exact keep (ctx.power i (by omega))
    · intro u hu
      rcases List.mem_cons.mp hu with e|e
      · exact Nat.le_of_lt (old _ (by simp [e]))
      rcases List.mem_cons.mp e with e|e
      · exact Nat.le_of_eq e
      exact Nat.le_of_lt (old _ (by simp [e]))

theorem Reservoir.attach (ctx : Reservoir g h V xs) (hg : 3 ≤ g)
    {e : Nat} (he : e < h) :
    Reservoir g h ((g-1)*V+g^e) (((g-1)*V+g^e)::xs) := by
  have hx := grows (a := g-1) (by omega) (ctx.large 1 (by simp))
  have old : ∀ u ∈ 1 :: xs, u < (g-1)*V+g^e := by
    intro u hu
    have := ctx.large u hu
    omega
  refine ⟨?_, fun i hi => keep (ctx.power i hi), by simp, ?_⟩
  · refine Chain.step ctx.chain old (g^e :: List.replicate (g-1) V)
      (by simp; omega) (by simp; omega) ?_ ?_
    · intro u hu
      rcases List.mem_cons.mp hu with a|a
      · rw [a]
        exact ctx.power e (by omega)
      rw [(List.mem_replicate.mp a).2]
      exact ctx.last
    · rw [List.sum_cons, List.sum_replicate_nat, Nat.add_comm]
  · intro u hu
    rcases List.mem_cons.mp hu with b|b
    · exact Nat.le_of_lt (old _ (by simp [b]))
    rcases List.mem_cons.mp b with b|b
    · exact Nat.le_of_eq b
    exact Nat.le_of_lt (old _ (by simp [b]))

private theorem remove_label (l r : Code) {e : Nat}
    (perm : ((l ++ (p,e)::r).map Prod.fst).Perm (List.range (p+1))) :
    ((l++r).map Prod.fst).Perm (List.range p) := by
  rw [List.range_succ] at perm
  have a : (p::((l++r).map Prod.fst)).Perm ((l ++ (p,e)::r).map Prod.fst) :=
    ((List.perm_middle (a := (p,e)) (l₁ := l) (l₂ := r)).map Prod.fst).symm
  exact (a.trans (perm.trans List.perm_append_comm)).cons_inv

/-- Read the labels in descending order.  The extra g^h in the last
inequality pays for all later summands in one geometric estimate. -/
theorem run (hg : 3 ≤ g) (ctx : Reservoir g h V xs)
    (ys : Code) (perm : (ys.map Prod.fst).Perm (List.range p))
    (bounds : ∀ z ∈ ys, z.2 < h) :
    ∃ zs, Reservoir g h (V*(g-1)^p+mass g ys) zs ∧
      zs.length = xs.length+p ∧
      V*(g-1)^p+mass g ys+g^h ≤ (V+g^h)*(g-1)^p := by
  induction p generalizing ys V xs with
  | zero =>
    have e : ys = [] := List.length_eq_zero_iff.mp (by simpa using perm.length_eq)
    simpa [e, mass] using (show ∃ zs, Reservoir g h V zs ∧ zs.length=xs.length from
      ⟨xs,ctx,rfl⟩)
  | succ p ih =>
    have mem : p ∈ ys.map Prod.fst := perm.mem_iff.mpr (List.mem_range.mpr (by omega))
    obtain ⟨⟨i,e⟩, he, hi⟩ := List.mem_map.mp mem
    change i=p at hi
    subst i
    have eh : e<h := bounds (p,e) he
    obtain ⟨l,r,rfl⟩ := List.append_of_mem he
    have rest : ∀ z ∈ l++r, z.2 < h := by
      intro z hz
      apply bounds z
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      grind
    obtain ⟨zs,step,size,cap⟩ :=
      ih (ctx.attach hg eh) (l++r) (remove_label l r perm) rest
    have same : V*(g-1)^(p+1)+mass g (l ++ (p,e)::r) =
        ((g-1)*V+g^e)*(g-1)^p + mass g (l++r) := by
      rw [Nat.pow_succ, mass_middle, Nat.add_mul]
      ac_rfl
    rw [same]
    refine ⟨zs, step, by rw [size,List.length_cons]; omega, ?_⟩
    apply Nat.le_trans cap
    have small := Nat.pow_le_pow_right (by omega : 0<g) (Nat.le_of_lt eh)
    have room := Nat.mul_le_mul_right (g^h) (show 2 ≤ g-1 by omega)
    have le : (g-1)*V+g^e+g^h ≤ (V+g^h)*(g-1) := by
      rw [Nat.add_mul, Nat.mul_comm V, Nat.mul_comm (g^h)]
      omega
    rw [Nat.pow_succ, Nat.mul_comm ((g-1)^p), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ le

end FanIn.Separation
