import FtGraph

/-!
Two cases for the top sum. If a parent is saturated, that parent
supplies the full powers and following deficient occurrences supplies a
disjoint sequence of paid values. If no parent is saturated, the average
forces another near-capacity subproblem at one lower depth.
-/

namespace FanIn.Tail
variable {g x d b : Nat} {net : Graph}

theorem step_power (hg : 2 ≤ g) (d : Nat) :
    g^(d+1) = g^d+(g-1)*g^d := by
  rw [Nat.pow_succ,Nat.mul_comm, Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right (g^d) (show 1≤g by omega)
  rw [Nat.one_mul] at this
  omega

theorem near_large (hg : 2 ≤ g) (bd : b≤d)
    (near : g^(d+1) < x+(g-1)*g^b) : g^d < x := by
  have := Nat.mul_le_mul_left (g-1) (Nat.pow_le_pow_right (by omega : 0<g) bd)
  rw [step_power hg] at near
  omega

theorem power_ge_one (hg : 2 ≤ g) (d : Nat) : 1≤g^d :=
  Nat.pow_pos (by omega)

theorem power_step (hg : 2 ≤ g) (d : Nat) : g^d < g^(d+1) :=
  Nat.pow_lt_pow_right hg (Nat.lt_succ_self d)

/-- The average guarantees a parent greater than t if x > gt. -/
theorem from_average (c : Circuit g net) (h : Ready net (d+1) x)
    (hx : 1<x) {t : Nat} (big : g*t < x) :
    ∃ y, Ready net d y ∧ t < y := by
  obtain ⟨a,lo,la,sz,old⟩ := h.parents c (by omega)
  apply Classical.byContradiction
  intro bad
  have no (v : Nat) (hv : Ready net d v) : v≤t :=
    Nat.le_of_not_lt (fun z => bad ⟨v,hv,z⟩)
  have le := sum_cap (z:=t) a (fun v hv => no v (old v hv))
  have := Nat.mul_le_mul_right t la
  omega

theorem full_parent (hg : 2≤g) (c : Circuit g net) (h : Ready net (d+1) (g^(d+1))) :
    Ready net d (g^d) := by
  have step := power_step hg d
  have pos := power_ge_one hg d
  have high : g*(g^d-1)<g^(d+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (g^d)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨y,hy,lt⟩ := from_average c h (by omega) high
  have := hy.capacity hg c
  rwa [show g^d=y by omega]

theorem saturated (hg : 2≤g) (c : Circuit g net) (h : Ready net d (g^d)) :
    Counted net (g^d) d := by
  induction d with
  | zero => exact .empty _ _
  | succ d ih =>
    have lt := power_step hg d
    have big := Nat.lt_of_le_of_lt (power_ge_one hg d) lt
    exact (ih (full_parent hg c h)).push lt big (h.paid big)

/-- A deficit below the capacity of one parent cannot be caused by
missing an entire parent. A deficient parent inherits a deficit at
most the total deficit of the sum. -/
theorem deficient_parent (hg : 2≤g) (c : Circuit g net) (h : Ready net (d+1) x)
    (bd : b<d) (near : g^(d+1) < x+(g-1)*g^b) (lt : x<g^(d+1)) :
    ∃ y, Ready net d y ∧ y<g^d ∧ g^d < y+(g-1)*g^b := by
  have large := near_large hg (Nat.le_of_lt bd) near
  have one := power_ge_one hg d
  obtain ⟨a,lo,la,sz,old⟩ := h.parents c (by omega)
  have gap : (g-1)*g^b < g^d := by
    have := step_power hg b
    have := Nat.pow_le_pow_right (by omega : 0<g) (show b+1≤d from bd)
    have := power_ge_one hg b
    omega
  have full : a.length=g := by
    apply Classical.byContradiction
    intro ne
    have small := Nat.mul_le_mul_right (g^d) (show a.length≤g-1 by omega)
    have bound := sum_cap a (fun v hv => (old v hv).capacity hg c)
    rw [step_power hg] at near
    omega
  have missing : ∃ y ∈ a, y<g^d := by
    apply Classical.byContradiction
    intro bad
    have no (v : Nat) (hv : v ∈ a) : g^d ≤ v :=
      Nat.le_of_not_lt (fun z => bad ⟨v,hv,z⟩)
    have exacts : a.sum=a.length*g^d := by
      clear full lo la sz bad
      induction a with
      | nil => simp
      | cons u us ih =>
        have p := old u (by simp)
        have e := Nat.le_antisymm (p.capacity hg c) (no u (by simp))
        rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm,e]
        exact congrArg (·+g^d) (ih (fun v hv => old v (by simp [hv]))
          (fun v hv => no v (by simp [hv])))
    rw [full,sz,Nat.mul_comm,←Nat.pow_succ] at exacts
    exact Nat.ne_of_lt lt exacts
  obtain ⟨y,hy,ly⟩ := missing
  refine ⟨y,old _ hy,ly,?_⟩
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hy
  have cap : ∀ u ∈ l++r, u≤g^d := by
    intro u hu
    exact (old u (by simp only [List.mem_append,List.mem_cons] at hu ⊢; grind)).capacity hg c
  have bound := sum_cap _ cap
  have len : (l++r).length = g-1 := by
    simp only [List.length_append,List.length_cons] at full ⊢
    omega
  rw [len,List.sum_append] at bound
  rw [List.sum_append,List.sum_cons] at sz
  rw [step_power hg] at near
  omega

/-- With a saturated parent, combine the two paths recursively, in
increasing order of witness value. This avoids any tree-size charge
for a repeated occurrence of a physical gate. -/
theorem with_saturated (hg : 2≤g) (c : Circuit g net) (h : Ready net (d+1) x)
    (full : Ready net d (g^d)) (bd : b≤d)
    (near : g^(d+1)<x+(g-1)*g^b) (lt : x<g^(d+1)) :
    Counted net x (d+1+(d-b)) := by
  induction d generalizing x with
  | zero =>
    have one := power_ge_one hg 0
    have big := Nat.lt_of_le_of_lt one (near_large hg bd near)
    rw [Nat.zero_sub,Nat.add_zero]
    exact (Counted.empty net 1).push big big (h.paid big)
  | succ d ih =>
    have large := near_large hg bd near
    have one := power_ge_one hg (d+1)
    have big := Nat.lt_of_le_of_lt one large
    rcases Nat.eq_or_lt_of_le bd with e|e
    · rw [e,Nat.sub_self,Nat.add_zero]
      exact (saturated hg c full).push large big (h.paid big)
    obtain ⟨y,hy,ylt,ynear⟩ := deficient_parent hg c h e near lt
    have part := ih hy (full_parent hg c full) (by omega) ynear ylt
    have full_big := Nat.lt_of_le_of_lt (power_ge_one hg d) (power_step hg d)
    have all := (part.push ylt full_big (full.paid full_big)).push large big (h.paid big)
    rw [show d+1+1+(d+1-b) = d+1+(d-b)+1+1 by omega]
    exact all

end FanIn.Tail
