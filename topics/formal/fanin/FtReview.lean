import FtBuild

/-!
Structural size lower bound for ordinary positive integer addition
circuits at exact minimum depth. The bound is uniform all the way
up to the unit deficit. The witness in `bands` counts distinct, nonunit
values even when equal results are recomputed by different gates.
-/
namespace FanIn.Tail

variable {g x d k b : Nat} {net : Graph}

/-- If the output falls short of capacity by less than (g-1)g^b,
the circuit contains at least 2d-1-b distinct paid values. -/
theorem bands (hg : 2≤g) (c : Circuit g net) (h : Ready net d x) (bd : b<d)
    (near : g^d < x+(g-1)*g^b) (lt : x<g^d) :
    Counted net x (2*d-1-b) := by
  induction d generalizing x b with
  | zero => omega
  | succ d ih =>
    have large := near_large hg (Nat.le_of_lt_succ bd) near
    have big := Nat.lt_of_le_of_lt (power_ge_one hg d) large
    by_cases full : Ready net d (g^d)
    · rw [show 2*(d+1)-1-b=d+1+(d-b) by omega]
      exact with_saturated hg c h full (Nat.le_of_lt_succ bd) near lt
    cases b with
    | zero =>
      have high : g*(g^d-1)<x := by
        rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm g (g^d)]
        rw [Nat.pow_zero,Nat.mul_one,Nat.pow_succ] at near
        omega
      obtain ⟨y,hy,ly⟩ := from_average c h big high
      have cap := hy.capacity hg c
      exact False.elim (full (show g^d=y by omega ▸ hy))
    | succ b =>
      have low : b < d := by omega
      have sub : (g-1)*g^b ≤ g^d := by
        have raise := Nat.pow_le_pow_right (by omega : 0<g) (show b+1≤d from low)
        rw [step_power hg] at raise
        omega
      have cmp : g*(g^d-(g-1)*g^b) < x := by
        rw [Nat.mul_sub]
        rw [Nat.pow_succ,Nat.pow_succ,
          show (g-1)*(g^b*g)=g*((g-1)*g^b) by ac_rfl,Nat.mul_comm (g^d) g] at near
        omega
      obtain ⟨y,hy,ly⟩ := from_average c h big cmp
      have cap := hy.capacity hg c
      have below : y<g^d := by
        rcases Nat.eq_or_lt_of_le cap with e|e
        · exact False.elim (full (e ▸ hy))
        · exact e
      have prior := ih hy low (by omega) below
      rw [show 2*(d+1)-1-(b+1)=2*d-1-b+1 by omega]
      exact prior.push (by omega) big (h.paid big)

theorem band_cost (hg : 2≤g) (c : Circuit g net) (h : Ready net d x) (bd : b<d)
    (near : g^d < x+(g-1)*g^b) (lt : x<g^d) :
    2*d-1-b ≤ (outputs net).eraseDups.length ∧ 2*d-1-b ≤ net.length := by
  have w := bands hg c h bd near lt
  exact ⟨w.distinct,w.cost⟩

/-- The manuscript's near-capacity threshold. The third and fourth
arithmetic hypotheses give exactly 1 - g^(-k) < x/g^d < 1,
with the denominator cleared. -/
theorem forced (hg : 2≤g) (c : Circuit g net) (h : Ready net d x)
    (hk : 1≤k) (kd : k≤d) (near : g^d < x+g^(d-k)) (lt : x<g^d) :
    Counted net x (d+k-1) := by
  have le := Nat.mul_le_mul_right (g^(d-k)) (show 1≤g-1 by omega)
  rw [Nat.one_mul] at le
  rw [show d+k-1=2*d-1-(d-k) by omega]
  exact bands hg c h (by omega) (by omega) lt

/-- Version phrased directly using the physical gate count. -/
theorem size (hg : 2≤g) (c : Circuit g net) (h : Ready net d x)
    (hk : 1≤k) (kd : k≤d) (near : g^d < x+g^(d-k)) (lt : x<g^d) :
    d+k-1 ≤ net.length :=
  (forced hg c h hk kd near lt).cost

theorem distinct (hg : 2≤g) (c : Circuit g net) (h : Ready net d x)
    (hk : 1≤k) (kd : k≤d) (near : g^d < x+g^(d-k)) (lt : x<g^d) :
    d+k-1 ≤ (outputs net).eraseDups.length :=
  (forced hg c h hk kd near lt).distinct

/-- Strict relative loss less than g^(-k), with no auxiliary restriction
on d-k. Integrality forces d>k in the nonempty case. -/
theorem relative (hg : 2≤g) (c : Circuit g net) (h : Ready net d x)
    (hk : 1≤k) (near : (g^d-x)*g^k < g^d) (lt : x<g^d) :
    k<d ∧ d+k-1 ≤ (outputs net).eraseDups.length ∧ d+k-1 ≤ net.length := by
  have lo := Nat.mul_le_mul_right (g^k) (show 1 ≤ g^d-x by omega)
  rw [Nat.one_mul] at lo
  have kd : k<d := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.pow_le_pow_right (by omega : 0<g) bad
    omega
  have target : g^d-x < g^(d-k) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=g^k)
    rw [←Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt kd)]
    exact near
  have w := forced hg c h hk (Nat.le_of_lt kd) (by omega) lt
  exact ⟨kd,w.distinct,w.cost⟩

/-- Matching upper and lower bounds at every single-digit deficit
a*g^t, including the endpoint a=g-1 when it stays above the previous
power. No distinctness assumption is imposed on competing circuits. -/
theorem exact_digit {a : Nat} (hg : 2≤g) (ha : 1≤a) (ag : a<g) (m t : Nat)
    (proper : a<g-1 ∨ 1≤m) :
    let D := m+1+t
    let y := g^D-a*g^t
    let s := 2*m+t+(if a=g-1 then 0 else 1)
    Realizes g D y s ∧
      ∀ ns : Graph, Circuit g ns → Ready ns D y →
        s ≤ (outputs ns).eraseDups.length ∧ s ≤ ns.length := by
  refine ⟨reach_digit hg ha ag m t, ?_⟩
  intro ns c h
  have gp : 0<g := by omega
  have lg : g≤g^(m+1) := by
    simpa using (Nat.pow_le_pow_right gp (show 1≤m+1 by omega))
  have mass : a*g^t < g^(m+1+t) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos gp)
  have pos := Nat.mul_pos (show 0<a by omega) (Nat.pow_pos (n:=t) gp)
  have short : g^(m+1+t)-a*g^t < g^(m+1+t) := by omega

  by_cases e : a=g-1
  · have step := Nat.mul_lt_mul_of_pos_left (power_step hg t)
      (show 0<g-1 by omega)
    have high : g^(m+1+t) < g^(m+1+t)-a*g^t+(g-1)*g^(t+1) := by
      rw [e] at mass ⊢
      omega
    rw [ite_eq_left e,show 2*m+t+0=2*(m+1+t)-1-(t+1) by omega]
    exact band_cost hg c h (by omega) high short
  · have step := Nat.mul_lt_mul_of_pos_right (show a<g-1 by omega)
      (Nat.pow_pos (n:=t) gp)
    have high : g^(m+1+t) < g^(m+1+t)-a*g^t+(g-1)*g^t := by omega
    rw [ite_eq_right e,show 2*m+t+1=2*(m+1+t)-1-t by omega]
    exact band_cost hg c h (by omega) high short

#print axioms relative
#print axioms exact_digit
#print axioms bands
#print axioms band_cost
#print axioms forced
#print axioms size
#print axioms distinct

end FanIn.Tail
