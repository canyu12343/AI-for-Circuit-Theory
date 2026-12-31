import SdGates

/-! Exact path expansion. Both polarities, zero parents, repeated
subgraphs and unbounded exact right shifts are permitted. -/

namespace Shift.Depth

/-- The mass represented by one path is ±2^(up-down), and marks counts
designated shifted turns. Numerator and denominator stay separate. -/
structure Path where
  neg : Bool
  up : Nat
  down : Nat
  marks : Nat

def Path.mass (a : Nat) (t : Path) : Int :=
  signed t.neg (2^(a-t.down+t.up))

def Path.turn (s : Bool) (p r m : Nat) (t : Path) : Path :=
  ⟨s != t.neg, t.up+p, t.down+r, t.marks+m⟩

def Path.flag (j : Nat) (t : Path) : Nat := if j ≤ t.marks then 1 else 0

def count (j : Nat) (l : List Path) := (l.map (Path.flag j)).sum

def total (a : Nat) (l : List Path) := (l.map (Path.mass a)).sum

theorem count_zero (l : List Path) : count 0 l = l.length := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    change count 0 (q :: l) = _
    simp [count,Path.flag] at ih ⊢
    omega

theorem count_turns (s : Bool) (p r m : Nat) (l : List Path) (j : Nat) :
    count j (l.map (Path.turn s p r m)) = count (j-m) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h : Path.flag j (t.turn s p r m) = Path.flag (j-m) t := by
      change (if j ≤ t.marks + m then 1 else 0) = if j-m ≤ t.marks then 1 else 0
      simp only [show j ≤ t.marks + m ↔ j-m ≤ t.marks by omega]
    unfold count at *
    simp only [List.map_cons,List.sum_cons,h,ih]

theorem Path.mass_turn (t : Path) (s : Bool) (p r m a : Nat) :
    (t.turn s p r m).mass (a+r) = signed s (2^p * t.mass a) := by
  cases t with
  | mk u v w z =>
    simp only [Path.turn,Path.mass]
    rw [show a+r-(w+r)+(v+p) = p+(a-w+v) by omega,Int.pow_add]
    cases s <;> cases u <;> simp [signed,Int.mul_neg]

theorem total_turns (s : Bool) (p r m : Nat) (l : List Path) (a : Nat) :
    total (a+r) (l.map (Path.turn s p r m)) = signed s (2^p * total a l) := by
  induction l with
  | nil => simp [total,signed]
  | cons t l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,Path.mass_turn,ih,Int.mul_add]
    cases s <;> simp [signed] <;> omega

structure Paths (S d : Nat) (x : Int) (l : List Path) : Prop where
  bounded : ∀ t ∈ l, t.up ≤ S*t.marks
  tails : ∀ j, count j l ≤ tail d j
  value : ∀ a, (∀ t ∈ l, t.down ≤ a) → total a l = 2^a*x

variable {S d : Nat} {x y z : Int} {l k : List Path}

theorem Paths.length (q : Paths S d x l) : l.length ≤ 2^d := by
  simpa only [count_zero,tail_zero] using q.tails 0

theorem Paths.base (S d : Nat) : Paths S d 1 [⟨false,0,0,0⟩] := by
  constructor
  · simp
  · intro j
    by_cases h : j = 0
    · subst j
      rw [tail_zero,count_zero]
      exact Nat.pow_pos (by decide)
    simp [count,Path.flag,h]
  intro a _
  simp [total,Path.mass,signed]

theorem Paths.empty (S d : Nat) : Paths S d 0 [] := by
  constructor
  · simp
  · simp [count]
  simp [total]

theorem Paths.put {p r : Nat} (sx sy : Bool)
    (left : Paths S d x l) (right : Paths S d y k)
    (cap : p ≤ S) (eq : (2:Int)^r * z = signed sx (2^p*x) + signed sy y) :
    Paths S (d+1) z (l.map (Path.turn sx p r 1) ++ k.map (Path.turn sy 0 r 0)) := by
  constructor
  · intro t mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have b := left.bounded u hu
      simp only [Path.turn,Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    simpa only [Path.turn,Nat.add_zero] using right.bounded u hu
  · intro j
    unfold count
    rw [List.map_append,List.sum_append,tail]
    change count j _ + count j _ ≤ _
    rw [count_turns,count_turns,Nat.sub_zero]
    exact Nat.add_le_add (left.tails _) (right.tails _)
  intro a all
  by_cases em : l = [] ∧ k = []
  · obtain ⟨rfl,rfl⟩ := em
    have hx := left.value 0 (by simp)
    have hy := right.value 0 (by simp)
    simp [total] at hx hy
    rw [← hx,← hy] at eq
    have hz : z = 0 := by
      have hzero : (2:Int)^r * z = 0 := by simpa [signed] using eq
      exact (Int.mul_eq_zero.mp hzero).resolve_left (Int.ne_of_gt (Int.pow_pos (by decide)))
    simp [hz,total]
  simp only [List.forall_mem_append,List.forall_mem_map,Path.turn] at all
  have hr : r ≤ a := by
    by_cases nl : l = []
    · have nk : k ≠ [] := fun e => em ⟨nl,e⟩
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil k nk
      have := all.2 t ht
      omega
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil l nl
    have := all.1 t ht
    omega
  let b := a-r
  have ea : a = b+r := by unfold b;omega
  have vl := left.value b (by
    intro t ht
    have := all.1 t ht
    unfold b
    omega)
  have vr := right.value b (by
    intro t ht
    have := all.2 t ht
    unfold b
    omega)
  rw [ea]
  unfold total
  rw [List.map_append,List.sum_append]
  change total (b+r) _ + total (b+r) _ = _
  rw [total_turns,total_turns,vl,vr,Int.pow_add,Int.mul_assoc,eq,Int.mul_add,
    Int.pow_zero,Int.one_mul]
  have com : (2:Int)^p * (2^b*x) = 2^b * (2^p*x) := by
    rw [← Int.mul_assoc,Int.mul_comm ((2:Int)^p),Int.mul_assoc]
  rw [com]
  cases sx <;> cases sy <;> simp [signed,Int.mul_neg]

theorem Circuit.expansion (c : Circuit S d x) : ∃ l, Paths S d x l := by
  induction c with
  | unit => exact ⟨_,Paths.base _ _⟩
  | zero => exact ⟨_,Paths.empty _ _⟩
  | gate sx sy _ _ cap eq ihl ihr =>
    obtain ⟨l,hl⟩ := ihl
    obtain ⟨k,hk⟩ := ihr
    exact ⟨_,hl.put sx sy hk cap eq⟩

end Shift.Depth
