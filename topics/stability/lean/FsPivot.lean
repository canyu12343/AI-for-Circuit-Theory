import FsThin

/- The pivotal row can be selected first. In the remaining minor
   every coefficient is still a difference of two bits. -/
namespace FiniteShift.Pivot
open Breakpoint Breakpoint.Sharper Breakpoint.Tight RootThree
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
variable {I : Type} {A B : List (Vec I)} {b c : Vec I} {k L N : Nat}
    {r : List Nat} {u v : Vec Nat} {q : Int}

theorem unit_bound_row {rs : List I} {j : I} (len : rs.length=B.length)
    (small : ∀ x∈B, ∀ i,(x i).natAbs ≤ 1)
    (rhs : ∀ i, (b i).natAbs ≤ L)
    (budget : (b j).natAbs + weight (fun x : Vec I => x j) B * L ≤ 2*L) :
    (minor (b::B) (j::rs)).natAbs ≤ L * (2 * shortCube B.length) := by
  have b₀ := Tight.short_plain small len
  have b₁ : ∀ t, t.Sublist B → t.length+1=B.length →
      (minor (b::t) rs).natAbs ≤ L * shortCube B.length := by
    intro t ht l
    rw [← l]
    exact Tight.short_augmented (fun _ h => small _ (ht.subset h)) rhs (len.trans l.symm)
  have e := ext_sub (m:=fun t => minor (b::t) rs) (fun x : Vec I => x j) b₁
  rw [expand_row,ext]
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ b₀) e)
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ budget) (Nat.le_of_eq (by ac_rfl))


theorem unit_basis (len : A.length ≤ k) (small : ∀ x∈A, ∀ i,(x i).natAbs ≤ 1)
    (rhs : ∀ i, (b i).natAbs ≤ L)
    (j : I) (hit : ∃ x∈A, x j ≠ 0)
    (budget : (b j).natAbs + weight (fun x : Vec I => x j) A * L ≤ 2*L)
    (large : L*(2*shortCube k) < N) : Suitable A b N := by
  obtain ⟨B,rs,sub,l,non,ann⟩ := choose_first A j hit
  refine ⟨B,j::rs,sub,l,non,ann,?_⟩
  intro i
  have nd := minor_unique non
  have p := Nat.le_trans (nd.length_le_of_subset sub) len
  have w := weight_mono (fun x : Vec I => x j) nd sub
  have u := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right L w) _) budget
  rw [row_perm (List.Perm.swap j i rs)]
  have bound := unit_bound_row (rs:=i::rs) l (fun _ h => small _ (sub h)) rhs u
  exact Nat.lt_of_le_of_lt (Nat.le_trans bound
    (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 2 (short_mono p)))) large


structure Tile (r : List Nat) (N L : Nat) (u : Vec Nat) where
  a : Vec Nat
  c : Int
  small : ∀ j∈r,(a j).natAbs ≤ 1
  near : (lin r N u a c).natAbs ≤ L

private def d (j : Nat) (t : Tile r N L u) := t.a j
private def offset (t : Tile r N L u) := -lin r N u t.a t.c

private theorem wmap {I : Type} (a : I → Int) (D : Nat → I) (rs : List Nat) :
    weight a (rs.map D) = weight (fun j => a (D j)) rs := by
  induction rs with
  | nil => rfl
  | cons j rs ih => rw [List.map_cons,weight,weight,ih]


def Room (k L N : Nat) := L<N ∧ L*(2*shortCube k)<N

theorem pivot_rates (nd : r.Nodup) (len : r.length≤k)
    (thin : Thin r N L u) (large : Room k L N) :
    ∃ q : Int, q≠0 ∧ q.natAbs ≤ box k ∧ ∃ v,∀ (a : Vec Nat) (c : Int), (∀ j∈r,(a j).natAbs≤1) →
        (lin r N u a c).natAbs ≤ L → lin r q v a c=0 := by
  let D : Nat → Vec (Tile r N L u) := d
  let c := fun (t : Tile r N L u) => -t.c
  let rhsV : Vec (Tile r N L u) := offset
  have sm : ∀ x∈r.map D, ∀ i, (x i).natAbs≤1 := by
    intro x hx i
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact i.small _ hj
  have rhs : ∀ i,(rhsV i).natAbs≤L := by
    intro i
    rw [show rhsV i = -lin r N u i.a i.c from rfl,Int.natAbs_neg]
    exact i.near
  have sol : Span (r.map D) (fun i => (N:Int)*c i-rhsV i) := by
    have w : (fun i => (N:Int)*c i-rhsV i) = (fun i => dot r (fun j => D j i) u) := by
      funext i
      unfold rhsV offset c lin D d
      grind only
    rw [w]
    exact span_dot r D u
  have sz : (r.map D).length ≤ k := by simpa using len
  obtain ⟨a0,c0,small,⟨j,hj,non⟩,near,budget⟩:=thin
  let i : Tile r N L u := ⟨a0,c0,small,near⟩
  have basis : Suitable (r.map D) rhsV N := by
    apply unit_basis sz sm rhs i ⟨D j,List.mem_map.mpr ⟨_,hj,rfl⟩,non⟩ _ large.2
    rw [wmap]
    change (-lin r N u a0 c0).natAbs + weight a0 r * L ≤ 2 * L
    rw [Int.natAbs_neg]
    exact budget
  obtain ⟨q,n,h,a⟩ := solve sz (fun x m y=>by have:=sm x m y;omega) basis sol
  obtain ⟨v,e⟩ := a.extract nd
  refine ⟨q,n,h,v,?_⟩
  intro x y bound good
  have w := e ⟨x,y,bound,good⟩
  dsimp only [D,d,c] at w
  unfold lin
  rw [w]
  grind only

#print axioms pivot_rates
end FiniteShift.Pivot
