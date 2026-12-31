import CyclicTight
import CyclicSharperRates

/-!
In the absence of a sparse row, the next shift and its negative
are both disjoint from the list of possible old valuations.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {N L h k : Nat} {u : Vec Nat} {s : Int}

def Source (N L : Nat) (u : Vec Nat) (h : Nat) (s : Int) :=
  (∃ j<h, s=u j) ∨ ∃ c : Int, (N:Int)*c≤s ∧ s≤(N:Int)*c+L

theorem Source.mono (z : Source N L u h s) (le : h≤k) : Source N L u k s := by
  rcases z with ⟨j,hj,e⟩|v
  · exact .inl ⟨j,Nat.lt_of_lt_of_le hj le,e⟩
  exact .inr v

def axis (i : Nat) : Vec Nat := fun j => if j=i then 1 else 0

theorem axis_range (i j : Nat) : 0 ≤ axis i j ∧ axis i j ≤ 1 := by
  unfold axis
  split <;> omega

theorem dot_swap (r : List Nat) (x y : Vec Nat) : dot r x y = dot r y x := by
  induction r with
  | nil => rfl
  | cons i r ih => rw [dot,dot,Int.mul_comm,ih]

theorem dot_axis (u : Vec Nat) (m : h<k) :
    dot (List.range k) (axis h) u = u h := by
  unfold axis
  rw [dot_swap,dot_unit _ _ _ List.nodup_range,ite_eq_left (List.mem_range.mpr m)]

theorem weight_axis (h : Nat) {r : List Nat} (nd : r.Nodup) :
    weight (axis h) r = if h∈r then 1 else 0 := by
  induction r with
  | nil => simp [weight]
  | cons i r ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    rw [weight,ih n]
    by_cases e : i=h
    · subst i
      simp [axis,no]
    simp [axis,e,Ne.symm e]

theorem weight_pair (a b : Vec Nat) (r : List Nat) :
    weight (fun i => a i+b i) r ≤ weight a r + weight b r ∧
    weight (fun i => a i-b i) r ≤ weight a r + weight b r := by
  induction r with
  | nil => simp [weight]
  | cons i r ih =>
    have := Int.natAbs_add_le (a i) (b i)
    have := Int.natAbs_sub_le (a i) (b i)
    simp only [weight]
    omega

private theorem single (m : h<k) (c : Int) (near : ((N:Int)*c+u h).natAbs ≤ L) :
    Sparse (List.range k) N L u := by
  have e : lin (List.range k) N u (axis h) c = (N:Int)*c+u h := by
    rw [lin,dot_axis u m]
  refine ⟨axis h,c,fun j _ => by have := axis_range h j; omega,
    ⟨h,List.mem_range.mpr m,by simp [axis]⟩,by omega,by omega,?_⟩
  rw [weight_axis _ List.nodup_range,ite_eq_left (List.mem_range.mpr m),Nat.one_mul]
  omega

private theorem pair (N L : Nat) {j : Nat} (m : h<k) (le : j<h)
    (eq : u h=u j ∨ -u h=u j) : Sparse (List.range k) N L u := by
  have x := List.mem_range.mpr m
  have lt := Nat.lt_trans le m
  have y := List.mem_range.mpr lt
  have z := weight_pair (axis h) (axis j) (List.range k)
  rw [weight_axis _ List.nodup_range,weight_axis _ List.nodup_range,
      ite_eq_left x,ite_eq_left y] at z
  have rows : ∃ a, (∀ i, -1 ≤ a i ∧ a i ≤ 2) ∧ a h ≠ 0 ∧
      dot (List.range k) a u=0 ∧ weight a (List.range k) ≤ 2 := by
    rcases eq with e|e
    · refine ⟨fun i => axis h i-axis j i,?_,?_,?_,z.2⟩
      · intro i
        dsimp only
        have := axis_range h i
        have := axis_range j i
        omega
      · simp [axis,Nat.ne_of_gt le]
      · rw [dot_fsub,dot_axis u m,dot_axis u lt,e,Int.sub_self]
    · refine ⟨fun i => axis h i+axis j i,?_,?_,?_,z.1⟩
      · intro i
        dsimp only
        have := axis_range h i
        have := axis_range j i
        omega
      · simp [axis,Nat.ne_of_gt le]
      · rw [dot_plus,dot_axis u m,dot_axis u lt,← e]
        omega
  obtain ⟨a,sm,n,zero,w⟩ := rows
  refine ⟨a,0,fun i _ => sm i,⟨h,x,n⟩,?_⟩
  rw [lin,Int.mul_zero,zero,Int.zero_add]
  have := Nat.mul_le_mul_right L w
  omega

theorem source_excludes (clean : ¬ Sparse (List.range k) N L u) (m : h<k) :
    ¬ Source N L u h (u h) ∧ ¬ Source N L u h (-u h) := by
  constructor
  · rintro (⟨j,hj,e⟩|⟨c,lo,hi⟩)
    · exact clean (pair N L m hj (.inl e))
    · exact clean (single m (-c) (by rw [Int.mul_neg]; omega))
  · rintro (⟨j,hj,e⟩|⟨c,lo,hi⟩)
    · exact clean (pair N L m hj (.inr e))
    exact clean (single m c (by omega))

end Breakpoint.Sharper
