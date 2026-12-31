import SdTruncate

/-! High bits of an exact target. No bound on the magnitude of a large
cancelling term is needed, since whole multiples of 2^h are discarded. -/

namespace Shift.Depth

variable {h H n a S d j w : Nat} {x e m : Int} {l : List Nat}

/-- Convert a scaled interval to an exact floor estimate. -/
theorem unscale {c t : Int}
    (lo : c*2^(a+H) - 2^a*x ≤ t*2^(a+H))
    (hi : 2^a*x - c*2^(a+H) ≤ t*2^(a+H)) :
    c-t ≤ x/2^H ∧ x/2^H ≤ c+t := by
  have cancel : ∀ u : Int, u*2^(a+H) = 2^a * (u*2^H) := by
    intro u
    rw [Int.pow_add,← Int.mul_assoc,Int.mul_comm u,Int.mul_assoc]
  constructor
  · apply (Int.le_ediv_iff_mul_le (p2pos H)).mpr
    apply Int.le_of_mul_le_mul_left _ (p2pos a)
    rw [← cancel,Int.sub_mul]
    omega
  apply Int.ediv_le_of_le_mul (p2pos H)
  apply Int.le_of_mul_le_mul_left _ (p2pos a)
  rw [← cancel,Int.add_mul]
  omega

theorem Approx.floor_error
    (p : Approx h n (2^(a+H)) e (2^a*x) l m) (small : e ≤ 2^(a+H)) :
    ∃ err : Int, l.length + err.natAbs ≤ n+1 ∧
        x/2^H = val l + err + m*2^h := by
  let c := val l + m*2^h
  let t := (n:Int)-l.length+1
  have u : t*2^(a+H) = ((n:Int)-l.length)*2^(a+H) + 2^(a+H) := by
    unfold t
    rw [Int.add_mul,Int.one_mul]
  have hlo : c*2^(a+H) - 2^a*x ≤ t*2^(a+H) := by
    rw [u]
    exact Int.le_trans p.lower (Int.add_le_add_left small _)
  have hhi : 2^a*x - c*2^(a+H) ≤ t*2^(a+H) := by
    rw [u]
    exact Int.le_trans p.upper (Int.add_le_add_left small _)
  have g := unscale hlo hhi
  refine ⟨x/2^H-c,?_,?_⟩
  · unfold t at g
    omega
  unfold c
  omega

/-- At most T(d,j) signed powers with active exponents below h, plus a
small signed error and an integral multiple of 2^h. The number of
active powers plus the absolute error is at most T(d,j)+1. -/
theorem Paths.high {k : List Path} (p : Paths S d x k) (cut : Cut S d j H) (h : Nat) :
    ∃ l m err, valid h l ∧ l.length ≤ tail d j ∧
      l.length + Int.natAbs err ≤ tail d j + 1 ∧ x/2^H = val l + err + m*2^h := by
  obtain ⟨a,da,all⟩ := clear_down k d
  obtain ⟨l,m,hl⟩ := approximate_list k h cut p.bounded all
  rw [p.value a all] at hl
  obtain ⟨err,herr,e⟩ := hl.floor_error (aggregate_loss da p.length H)
  have ht := p.tails j
  exact ⟨l,m,err,hl.ok,Nat.le_trans hl.len ht,by omega,e⟩

theorem Circuit.high (c : Circuit S d x) (cut : Cut S d j H) (h : Nat) :
    ∃ l m err, valid h l ∧ l.length ≤ tail d j ∧
      l.length + Int.natAbs err ≤ tail d j + 1 ∧ x/2^H = val l + err + m*2^h := by
  obtain ⟨k,p⟩ := c.expansion
  exact p.high cut h

/-- Height h covers at least the residue of the last band and at least
half a band. This choice also works for j=0 if S is larger than w. -/
def height (w S j : Nat) : Nat := max (w-j*S) (min w (S/2))

theorem height_le (w S j : Nat) : height w S j ≤ w := by
  unfold height
  omega

theorem turn_cut (d j : Nat) (hj : j*S < w) (hd : j = 0 ∨ 2*d ≤ S) :
    Cut S d j (w - height w S j) := by
  rcases hd with h|le
  · exact .inl h
  cases j with
  | zero => exact .inl rfl
  | succ j =>
    have e : (j+1)*S = S*j + S := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j]
    refine .inr ?_
    unfold height
    rw [Nat.succ_sub_one]
    omega

/-- A DAG formulation of the high-word bound for the chosen height. -/
theorem Net.high {g : List Wire} (p : Net S g) (output : Feed g d x)
    (hj : j*S < w) (hd : j = 0 ∨ 2*d ≤ S) :
    ∃ l m err, valid (height w S j) l ∧ l.length ≤ tail d j ∧
      l.length + Int.natAbs err ≤ tail d j + 1 ∧
      x/2^(w-height w S j) = val l + err + m*2^(height w S j) :=
  (p.output output).high (turn_cut d j hj hd) _

end Shift.Depth
