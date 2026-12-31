import CyclicSharperSlope

/-!
One rate family admits all rows when it contains a sparse witness.
In the remaining case it uses only rows with one exceptional entry.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {r : List Nat} {u v : Vec Nat} {q : Int} {k N L : Nat}

def Sparse (r : List Nat) (N L : Nat) (u : Vec Nat) : Prop :=
  ∃ (a : Vec Nat) (c : Int), (∀ j∈r, -1 ≤ a j ∧ a j ≤ 2) ∧
    (∃ j∈r, a j ≠ 0) ∧ -2*(L:Int) ≤ lin r N u a c ∧ lin r N u a c ≤ (L:Int) ∧
    (lin r N u a c).natAbs + weight a r * L ≤ 2*L

def Mild (r : List Nat) (L : Nat) (a : Vec Nat) (x : Int) : Prop :=
  (∀ j∈r, (a j).natAbs ≤ 1) ∨
    (x.natAbs ≤ L ∧ ∃ j, ∀ i∈r, 1 < (a i).natAbs → i=j)

def Restricted (r : List Nat) (N L : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat) : Prop :=
  ∀ a c, (∀ j ∈ r, -1 ≤ a j ∧ a j ≤ 2) →
    -2*(L:Int) ≤ lin r N u a c → lin r N u a c ≤ (L:Int) →
    Mild r L a (lin r N u a c) → lin r q v a c = 0

private structure Trial (r : List Nat) (N L : Nat) (u : Vec Nat) where
  a : Vec Nat
  c : Int
  small : ∀ j ∈ r, -1 ≤ a j ∧ a j ≤ 2
  low : -2*(L:Int) ≤ lin r N u a c
  high : lin r N u a c ≤ (L:Int)
  extra : Sparse r N L u ∨ Mild r L a (lin r N u a c)

private def d (j : Nat) (i : Trial r N L u) := i.a j
private def b (i : Trial r N L u) := -lin r N u i.a i.c

private theorem exceptional (clean : ¬ Sparse r N L u) (i : Trial r N L u) :
    Exceptional Prod.snd (packed b L (r.map d)) (fun t => t.1 i) := by
  constructor
  · intro t m
    rcases List.mem_cons.mp m with rfl|m
    · have l := i.low
      have h := i.high
      dsimp only [b]
      omega
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have := i.small _ hj
      dsimp only [d]
      omega
  rcases i.extra.resolve_left clean with tern|⟨lo,j,wide⟩
  · have big : ∀ t∈packed b L (r.map d), t.2 < (t.1 i).natAbs → t=(b,L) := by
      intro t m bad
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact False.elim (Nat.not_lt_of_le (tern j hj) bad)
    exact fun _ hx _ hy px py => (big _ hx px).trans (big _ hy py).symm
  · have big : ∀ t∈packed b L (r.map d), t.2 < (t.1 i).natAbs → t=(d j,1) := by
      intro t m bad
      rcases List.mem_cons.mp m with rfl|m
      · dsimp only [b] at bad
        omega
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        rw [wide _ hz bad]
    exact fun _ hx _ hy px py => (big _ hx px).trans (big _ hy py).symm

private theorem wmap {I : Type} (a : I → Int) (D : Nat → I) (rs : List Nat) :
    weight a (rs.map D) = weight (fun j => a (D j)) rs := by
  induction rs with
  | nil => rfl
  | cons j rs ih => rw [List.map_cons,weight,weight,ih]

theorem rates (u : Vec Nat) (nd : r.Nodup) (len : r.length ≤ k) (pos : 0 < L)
    (large : L * max (2*box k) (spike (k+1)) < N) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box k ∧ ∃ v, Rates r N L u q v ∨
      (¬ Sparse r N L u ∧ Restricted r N L u q v) := by
  let D : Nat → Vec (Trial r N L u) := d
  let c := fun (t : Trial r N L u) => -t.c
  let rhsV : Vec (Trial r N L u) := b
  have sm : ∀ x∈r.map D, ∀ i, -1 ≤ x i ∧ x i ≤ 2 := by
    intro x hx i
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact i.small _ hj
  have rhs : ∀ i, -(L:Int) ≤ rhsV i ∧ rhsV i ≤ 2*(L:Int) := by
    intro i
    have a := i.low
    have z := i.high
    unfold rhsV b
    omega
  have sol : Span (r.map D) (fun i => (N:Int)*c i-rhsV i) := by
    have w : (fun i => (N:Int)*c i-rhsV i) = (fun i => dot r (fun j => D j i) u) := by
      funext i
      unfold rhsV b c lin D d
      grind only
    rw [w]
    exact span_dot r D u
  have sz : (r.map D).length ≤ k := by simpa using len
  have basis : Suitable (r.map D) rhsV N := by
    by_cases had : Sparse r N L u
    · have copy := had
      obtain ⟨a0,c0,small,⟨j,hj,non⟩,low,high,budget⟩ := copy
      let i : Trial r N L u := ⟨a0,c0,small,low,high,Or.inl had⟩
      apply sparse_basis sz sm pos rhs i ⟨D j,List.mem_map.mpr ⟨_,hj,rfl⟩,non⟩ _
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) large)
      rw [wmap]
      change (-lin r N u a0 c0).natAbs + weight a0 r * L ≤ 2 * L
      rw [Int.natAbs_neg]
      exact budget
    · exact regular_basis sz pos (exceptional had)
        (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) large)
  obtain ⟨q,n,h,a⟩ := solve sz sm basis sol
  obtain ⟨v,e⟩ := a.extract nd
  refine ⟨q,n,h,v,?_⟩
  have z : ∀ i : Trial r N L u, lin r q v i.a i.c=0 := by
    intro i
    have w := e i
    dsimp only [D,d,c] at w
    unfold lin
    rw [w]
    grind only
  by_cases had : Sparse r N L u
  · exact .inl (fun a c small low high => z ⟨a,c,small,low,high,.inl had⟩)
  · exact .inr ⟨had,fun a c small low high mild => z ⟨a,c,small,low,high,.inr mild⟩⟩

end Breakpoint.Sharper
