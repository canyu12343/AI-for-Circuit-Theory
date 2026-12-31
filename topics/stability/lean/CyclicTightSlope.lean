import CyclicTightBox
import QfPrivate

/-!
The denominator uses a rank-r minor. The threshold uses an augmented
minor of order r+1, with its last column bounded separately.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
variable {I : Type} {A : List (Vec I)} {rs : List I} {b : Vec I} {L : Nat}

private def unitCols (A : List (Vec I)) : List (Col I) := A.map (fun x => (x,1))

private theorem unit_cols (small : ∀ x ∈ A, ∀ i, -1 ≤ x i ∧ x i ≤ 2) :
    boxCols (unitCols A) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ⟨Nat.zero_lt_one, small _ hy⟩

private theorem unit_prod (A : List (Vec I)) : product (unitCols A) = 1 := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    unfold product unitCols at *
    simp only [List.map_cons,List.prod_cons,Nat.one_mul,ih]

theorem minor_bound (small : ∀ x ∈ A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (len : rs.length=A.length) : (minor A rs).natAbs ≤ box A.length := by
  have t := box_minor (unit_cols small) (show rs.length=(unitCols A).length by
    simp only [unitCols,List.length_map,len])
  rw [unit_prod] at t
  simpa [unitCols,Function.comp_def] using t

theorem augmented_bound (small : ∀ x ∈ A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (pos : 0 < L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (len : rs.length=A.length+1) :
    (minor (b::A) rs).natAbs ≤ L * box (A.length+1) := by
  have cap : boxCols ((b,L)::unitCols A) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨pos,rhs⟩
    exact unit_cols small _ h
  have t := box_minor cap (show rs.length=((b,L)::unitCols A).length by
    simp only [unitCols,List.length_map,List.length_cons,len])
  have p : product ((b,L)::unitCols A) = L := by
    change L * product (unitCols A) = L
    rw [unit_prod,Nat.mul_one]
  rw [p,Nat.mul_comm] at t
  simpa [unitCols,Function.comp_def] using t

theorem slope (A : List (Vec I)) (b c : Vec I) (k N L : Nat) (len : A.length ≤ k)
    (small : ∀ x ∈ A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (pos : 0 < L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (large : L * box (k+1) < N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box k ∧ Span A (fun i => q*c i) := by
  obtain ⟨B,rows,sub,l,non,ann⟩ := select_minor A
  have u := Nat.le_trans ((minor_unique non).length_le_of_subset sub) len
  have sm : ∀ x∈B, ∀ i, -1 ≤ x i ∧ x i ≤ 2 := fun x hx => small x (sub hx)
  refine ⟨minor B rows, non, Nat.le_trans (minor_bound sm l) (box_mono u), ?_⟩
  have z : ∀ i, minor (c::B) (i::rows) = 0 := by
    intro i
    have f := sol.kills (ann i)
    rw [minor,ext_first] at f
    have cap := augmented_bound sm pos rhs
      (show (i::rows).length=B.length+1 by simp [l])
    have lt := Nat.lt_of_le_of_lt (Nat.le_trans cap
      (Nat.mul_le_mul_left L (box_mono (Nat.add_le_add_right u 1)))) large
    change (ext b (minor B) (i::rows)).natAbs < N at lt
    have e : (N:Int)*ext c (minor B) (i::rows) = ext b (minor B) (i::rows) := by omega
    have van : ext b (minor B) (i::rows) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=N) ⟨_,e.symm⟩ lt
    rw [van] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (by omega)
  have p := ext_span (m:=fun i t => minor B (i::t)) (minor_span sub) c rows
  have e : (fun i => minor B rows*c i) = (fun i => ext c (fun t => minor B (i::t)) rows) := by
    funext i
    have w := z i
    rw [minor,ext] at w
    rw [Int.mul_comm]
    omega
  rw [e]
  exact p

variable {r : List Nat} {k N : Nat} {u v : Vec Nat} {q : Int}

def lin (r : List Nat) (n : Int) (u a : Vec Nat) (c : Int) := n*c + dot r a u

def Rates (r : List Nat) (N L : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat) : Prop :=
  ∀ a c, (∀ j ∈ r, -1 ≤ a j ∧ a j ≤ 2) →
    -2*(L:Int) ≤ lin r N u a c → lin r N u a c ≤ (L:Int) → lin r q v a c = 0

private structure Constraint (r : List Nat) (N L : Nat) (u : Vec Nat) where
  a : Vec Nat
  c : Int
  small : ∀ j ∈ r, -1 ≤ a j ∧ a j ≤ 2
  low : -2*(L:Int) ≤ lin r N u a c
  high : lin r N u a c ≤ (L:Int)

theorem rates (u : Vec Nat) (nd : r.Nodup) (len : r.length ≤ k) (pos : 0 < L)
    (large : L * box (k+1) < N) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box k ∧ ∃ v, Rates r N L u q v := by
  let d := fun j (t : Constraint r N L u) => t.a j
  let c := fun (t : Constraint r N L u) => -t.c
  let b := fun (t : Constraint r N L u) => -lin r N u t.a t.c
  have sm : ∀ x∈r.map d, ∀ i, -1 ≤ x i ∧ x i ≤ 2 := by
    intro x hx i
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact i.small _ hj
  have rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int) := by
    intro i
    have a := i.low
    have z := i.high
    unfold b
    omega
  have sol : Span (r.map d) (fun i => (N:Int)*c i-b i) := by
    have w : (fun i => (N:Int)*c i-b i) = (fun i => dot r (fun j => d j i) u) := by
      funext i
      unfold b c lin d
      grind only
    rw [w]
    exact span_dot r d u
  obtain ⟨q,n,h,a⟩ := slope (r.map d) b c k N L (by simpa using len)
    sm pos rhs large sol
  obtain ⟨v,e⟩ := a.extract nd
  refine ⟨q,n,h,v,?_⟩
  intro a b small low high
  have w := e ⟨a,b,small,low,high⟩
  dsimp only [d,c] at w
  unfold lin
  rw [w]
  grind only

end Breakpoint.Tight
