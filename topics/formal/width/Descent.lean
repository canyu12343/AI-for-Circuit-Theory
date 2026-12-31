import Boxes

/- If x is large, simultaneous approximation gives an integral direction d
orthogonal to every short row with a small right hand side. Moving by d
strictly reduces the maximum absolute coordinate. -/
namespace Safe.Block
variable {ι : Type} {p M q h R : Nat} {s t l : List ι} {i : ι} {a x d : ι → Int}

def dev (p q M : Nat) (x d : ι → Int) (i : ι) := (p:Int)*(q*x i-M*d i)

theorem exceptional (hp : 0<p) (hm : 0<M) (s t : List ι) (hit : (x i).natAbs=M) :
    ∃ q : Nat, 1≤q ∧ q≤p^(s.length+t.length) ∧ ∃ d : ι → Int,
      dev p q M x d i=0 ∧ ∀ j ∈ s++t, (dev p q M x d j).natAbs<M := by
  classical
  obtain ⟨q,lo,hi,d,good⟩ := approx hp hm x (s++t)
  rw [List.length_append] at hi
  have exact_one : ∃ z : Int, q*x i=(M:Int)*z := by
    rcases Int.natAbs_eq (x i) with eq|eq <;> rw [hit] at eq
    · exact ⟨q,by rw [eq,Int.mul_comm]⟩
    · exact ⟨-(q:Int),by rw [eq,Int.mul_neg,Int.mul_neg,Int.mul_comm]⟩
  obtain ⟨z,hz⟩ := exact_one
  let d' (j : ι) := if j=i then z else d j
  have zero : dev p q M x d' i=0 := by simp [dev,d',hz]
  refine ⟨q,lo,hi,d',zero,?_⟩
  intro j hj
  by_cases e : j=i
  · rw [e,zero];exact hm
  · simpa [dev,d',e] using good j hj

theorem dev_dot (p q M : Nat) (l : List ι) (a x d : ι → Int) :
    dot l a (dev p q M x d)=(p:Int)*(q*dot l a x-M*dot l a d) := by
  induction l with
  | nil => simp [dot]
  | cons i is ih =>
    rw [dot,dot,dot,ih,dev]
    grind

theorem dot_append (s t : List ι) (a x : ι → Int) :
    dot (s++t) a x = dot s a x + dot t a x := by
  induction s with
  | nil => simp [dot]
  | cons i is ih => rw [List.cons_append,dot,ih,dot,Int.add_assoc]

theorem dot_sub (l : List ι) (a x d : ι → Int) :
    dot l a (diff x d) = dot l a x - dot l a d := by
  induction l with
  | nil => simp [dot]
  | cons i is ih =>
    rw [dot,dot,dot,ih,diff,Int.mul_sub];omega

theorem dot_bound (a2 : ∀ i, -2≤a i ∧ a i≤2) (bound : ∀ i ∈ l, (x i).natAbs < M) :
    (dot l a x).natAbs ≤ 2*l.length*M := by
  induction l with
  | nil => simp [dot]
  | cons i is ih =>
    obtain ⟨hi,ht⟩ := List.forall_mem_cons.mp bound
    have tail := ih ht
    have ai := a2 i
    have head := Nat.mul_le_mul (by omega : (a i).natAbs≤2) (by omega : (x i).natAbs≤M)
    rw [dot,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    have h := Int.natAbs_add_le (a i*x i) (dot is a x)
    rw [Int.natAbs_mul] at h
    omega

theorem short_error (zero : dev p q M x d i=0)
    (good : ∀ j ∈ s++t, (dev p q M x d j).natAbs<M)
    (a2 : ∀ i, -2≤a i ∧ a i≤2) :
    ((p:Int)*(q*dot (s++i::t) a x-M*dot (s++i::t) a d)).natAbs ≤
      2*(s.length+t.length)*M := by
  rw [←dev_dot,dot_append,dot,zero,Int.mul_zero,Int.zero_add,←dot_append,←List.length_append]
  exact dot_bound a2 good

theorem shrink_coord {v z : Int} (hp : 1≤p) (pos : 1≤q)
    (le : q≤M) (b : v.natAbs ≤ M) (eps : ((p:Int)*(q*v-M*z)).natAbs<M) :
    (v-z).natAbs < M := by
  have id : (p:Int)*M*(v-z) = p*(↑(M-q):Int)*v + p*(q*v-M*z) := by
    rw [Int.natCast_sub le];grind
  have abs := Int.natAbs_add_le ((p:Int)*↑(M-q)*v) ((p:Int)*(q*v-M*z))
  rw [←id,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul] at abs
  simp only [Int.natAbs_natCast] at abs
  have lhs := Nat.mul_le_mul_left (p*(M-q)) b
  have right := Nat.mul_le_mul_right M (Nat.mul_le_mul_left p (show (M-q)+1≤M by omega))
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul] at right
  have mm := Nat.le_mul_of_pos_left M hp
  exact Nat.lt_of_mul_lt_mul_left (show p*M*(v-z).natAbs<p*M*M by omega)

theorem orthogonal {u v : Int}
    (small : (((2*(h+1):Nat):Int)*(q*u-M*v)).natAbs ≤ 2*h*M)
    (ql : q≤(2*(h+1))^h) (rhs : u.natAbs≤R)
    (large : (h+1)*R*(2*(h+1))^h<M) : v=0 := by
  let p := 2*(h+1)
  have id : (p:Int)*M*v = (p:Int)*q*u - (p:Int)*(q*u-M*v) := by grind
  have abs := Int.natAbs_sub_le ((p:Int)*q*u) ((p:Int)*(q*u-M*v))
  rw [←id,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul] at abs
  simp only [Int.natAbs_natCast] at abs
  have left := Nat.mul_le_mul (Nat.mul_le_mul_left p ql) rhs
  have ee : p*(2*(h+1))^h*R = 2*((h+1)*R*(2*(h+1))^h) := by unfold p;grind
  rw [ee] at left
  have ee' : p*M = 2*h*M + 2*M := by unfold p;grind
  change ((p:Int)*(q*u-M*v)).natAbs ≤ 2*h*M at small
  by_cases nen : 0<v.natAbs
  · have bad := Nat.le_mul_of_pos_right (p*M) nen
    omega
  · omega

#print axioms exceptional
#print axioms shrink_coord
end Safe.Block
