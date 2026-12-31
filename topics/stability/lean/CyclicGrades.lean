import CyclicFaithful

/-!
Projection to the three grades. The incoming polynomial is A+B' with
A in grade 0 and B' in grade u. The special case B'=U·B is stated separately.
-/

namespace RootThree.Cyclic
open Poly

def Pure (z : Int) (v : Seq) : Prop :=
  ∀ i : Int, (-i)%3 ≠ z%3 → v i = 0

theorem hom_iff (p : Poly) : Homogeneous p ↔ Pure 0 (seq p) := by
  unfold Homogeneous
  rw [eq_iff]
  constructor
  · intro h n ne
    have t := congrFun h n
    change (-n)%3 ≠ 0 at ne
    rw [seq_part, ite_eq_right ne] at t
    exact t.symm
  · intro h
    funext n
    rw [seq_part]
    split
    · rfl
    · exact (h n (by assumption)).symm

theorem Pure.add {z : Int} {v w : Seq} (p : Pure z v) (q : Pure z w) :
    Pure z (sum v w) := by
  intro n hn
  rw [sum,p n hn,q n hn,Rat.add_zero]

theorem Pure.mono {z t : Int} {v : Seq} (p : Pure z v) (m : Mon)
    (e : (z+m.s)%3=t%3) : Pure t (m.act v) := by
  intro n hn
  rw [Mon.act,p (n+m.s) (by omega),Rat.mul_zero]

theorem Pure.action {z t : Int} {v : Seq} (p : Pure z v)
    (r : Poly) (e : ∀ m ∈ r, (z+m.s)%3=t%3) : Pure t (op r v) := by
  induction r with
  | nil => exact fun _ _ => rfl
  | cons m r ih =>
    rw [op_cons]
    exact (p.mono m (e m List.mem_cons_self)).add
      (ih (fun n hn => e n (List.mem_cons_of_mem m hn)))

theorem Pure.r0 {z t : Int} {v : Seq} {f g h k : Mon} (p : Pure z v)
    (d : Grades f g h k) (e : z%3=t%3) : Pure t (op (R0 f g h k) v) := by
  obtain ⟨a,b,c,d⟩ := d
  apply p.action
  intro m hm
  simp [R0] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> simp only [Mon.one_s,Mon.mul_s] <;> omega

theorem Pure.r1 {z t : Int} {v : Seq} {f g h k : Mon} (p : Pure z v)
    (d : Grades f g h k) (e : (z+f.s)%3=t%3) : Pure t (op (R1 f g h k) v) := by
  obtain ⟨a,b,c,d⟩ := d
  apply p.action
  intro m hm
  simp [R1] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> (try simp only [Mon.mul_s]) <;> omega

theorem Pure.r2 {z t : Int} {v : Seq} {f g h k : Mon} (p : Pure z v)
    (d : Grades f g h k) (e : (z+f.s+f.s)%3=t%3) : Pure t (op (R2 f g h k) v) := by
  obtain ⟨a,b,c,d⟩ := d
  apply p.action
  intro m hm
  simp [R2] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> (try simp only [Mon.mul_s]) <;> omega

theorem disjoint {z : Int} {p q r : Seq} (d : z%3 ≠ 0)
    (p₀ : Pure 0 p) (q₁ : Pure z q) (r₂ : Pure (z+z) r)
    (h : Pure 0 (sum p (sum q r))) : q=zero ∧ r=zero := by
  constructor
  · funext n
    by_cases t : (-n)%3=z%3
    · have s := h n (by omega)
      rw [sum, sum, p₀ n (by omega), r₂ n (by omega), Rat.zero_add, Rat.add_zero] at s
      exact s
    · exact q₁ n t
  · funext n
    by_cases t : (-n)%3=(z+z)%3
    · have s := h n (by omega)
      rw [sum, sum, p₀ n (by omega), q₁ n (by omega), Rat.zero_add, Rat.zero_add] at s
      exact s
    · exact r₂ n t

def mid (f g : Mon) (a b : Poly) : Poly := product [1,g] (product [1,f] (a++b))

def last (h k : Mon) (o : Poly) : Poly := product [1,h,k] o

theorem expand_exit (f g h k : Mon) (a b : Poly) :
    seq (last h k (mid f g a b)) =
      sum (sum (op (R0 f g h k) (seq a)) (op (R2 f g h k) (seq b)))
        (sum (sum (op (R1 f g h k) (seq a)) (op (R0 f g h k) (seq b)))
             (sum (op (R2 f g h k) (seq a)) (op (R1 f g h k) (seq b)))) := by
  simp only [last, mid, seq_product, seq_append, R0, R1, R2,
    op_cons, op_nil, act_one, sum_zero]
  funext n
  simp only [sum, Mon.act, Mon.mul_r, Mon.mul_s, Int.add_left_comm, Int.add_comm]
  grind only

theorem homogeneous_forces {f g h k : Mon} {a b : Poly}
    (d : Grades f g h k) (x : Pure 0 (seq a)) (y : Pure f.s (seq b))
    (hT : Homogeneous (last h k (mid f g a b))) :
    sum (op (R1 f g h k) (seq a)) (op (R0 f g h k) (seq b)) = zero ∧
    sum (op (R2 f g h k) (seq a)) (op (R1 f g h k) (seq b)) = zero := by
  have s := (hom_iff _).mp hT
  rw [expand_exit] at s
  exact disjoint d.1
    ((x.r0 d (t:=0) rfl).add (y.r2 d (by omega)))
    ((x.r1 d (by omega)).add (y.r0 d rfl))
    ((x.r2 d (by omega)).add (y.r1 d rfl)) s

theorem exit_identity {f g h k : Mon} {a b : Poly}
    (d : Grades f g h k) (x : Pure 0 (seq a)) (y : Pure f.s (seq b))
    (hT : Homogeneous (last h k (mid f g a b)))
    (nz : seq (mid f g a b) ≠ zero) : Identity f g h k := by
  have e := homogeneous_forces d x y hT
  have t := eliminate e.1 e.2
  apply faithful _ (earliest_of_poly _ nz)
  rw [mid, seq_product, seq_product, seq_append, op_comm (product _ _) [1,g], op_comm (product _ _) [1,g],
      op_comm (product _ _) [1,f], op_comm (product _ _) [1,f], t]

end RootThree.Cyclic
