import SdWeight

/-! A smaller covering list via the nonadjacent step. -/

namespace Shift.Depth

def oddLifts (h : Nat) (s : Bool) (ys : List Int) :=
  ys.map (fun y => (4*y + signed s 1) % 2^(h+2))

/-- A list covering the residues of all signed sums of weight at most n,
with every entry taken modulo 2^h. No uniqueness is claimed. -/
def cover : Nat → Nat → List Int
  | 0, _ => [0]
  | _+1, 0 => [0]
  | 1, _+1 => [0,1]
  | h+2, n+1 => (cover (h+1) (n+1)).map (fun y => 2*y) ++
      (oddLifts h false (cover h n) ++ oddLifts h true (cover h n))

theorem zero_cover (h : Nat) : cover h 0 = [0] := by
  cases h <;> rw [cover]

theorem even_mod (h : Nat) (x : Int) :
    (2*x)%2^(h+1) = 2*(x%2^h) := by
  rw [Nat.add_comm h,Int.pow_add,Int.pow_one,
    Int.mul_emod_mul_of_pos _ _ (show (0:Int)<2 by decide)]

theorem odd_mod (h : Nat) (s : Bool) (x : Int) :
    (4*x+signed s 1)%2^(h+2) = (4*(x%2^h)+signed s 1)%2^(h+2) := by
  have e : (2:Int)^(h+2) = 4*2^h := by
    rw [Nat.add_comm h,Int.pow_add]
    rfl
  rw [e,Int.add_emod,Int.add_emod (4*(x%2^h)),
    Int.mul_emod_mul_of_pos _ _ (show (0:Int)<4 by decide),
    Int.mul_emod_mul_of_pos _ _ (show (0:Int)<4 by decide),Int.emod_emod]

theorem Weight.nil {x : Int} (p : Weight 0 x) : x = 0 := by
  cases p
  rfl

theorem Weight.mem (h : Nat) {n : Nat} {x : Int} (p : Weight n x) :
    x%2^h ∈ cover h n := by
  cases h with
  | zero => simp [cover]
  | succ h =>
    cases n with
    | zero => simp [zero_cover,p.nil]
    | succ n =>
      cases h with
      | zero =>
        rw [cover,Int.pow_one]
        have l := Int.emod_nonneg x (show (2:Int) ≠ 0 by decide)
        have u := Int.emod_lt_of_pos x (show (0:Int)<2 by decide)
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        omega
      | succ h =>
        rw [cover,List.mem_append]
        rcases p.step with ⟨y,hy,e⟩|⟨s,y,_,hy,e⟩
        · rw [e,even_mod (h+1)]
          exact .inl (List.mem_map.mpr ⟨_,hy.mem (h+1),rfl⟩)
        rw [e,odd_mod h s y]
        have m : (4*(y%2^h)+signed s 1)%2^(h+2) ∈ oddLifts h s (cover h n) :=
          List.mem_map.mpr ⟨_,hy.mem h,rfl⟩
        right
        cases s with
        | false => exact List.mem_append.mpr (.inl m)
        | true => exact List.mem_append.mpr (.inr m)
termination_by h

def ways (h n : Nat) := (cover h n).length

theorem ways_step (h n : Nat) :
    ways (h+2) (n+1) = ways (h+1) (n+1) + 2 * ways h n := by
  unfold ways
  rw [cover,List.length_append,List.length_append]
  simp only [oddLifts,List.length_map]
  omega

theorem Circuit.member {S d j H h n : Nat} {x : Int}
    (c : Circuit S d x) (cut : Cut S d j H) (hp : 0 < h)
    (allowed : tail d j ≤ n) : (x/2^H)%2^h ∈ Shift.Depth.cover h (n+1) := by
  obtain ⟨y,py,e⟩ := c.weight cut hp allowed
  rw [e]
  exact py.mem h

end Shift.Depth
