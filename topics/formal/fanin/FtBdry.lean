import FtFold

/-!
The last two levels when the deficit spans the entire previous
radix interval and there is no saturated parent.
-/
namespace FanIn.Tail
variable {g d a x y v : Nat} {net : Graph}

/-- A nonmaximal predecessor in the binary one-extra-step case may force
a second doubling just before the final addition. -/
theorem binary_boundary (c : Circuit 2 net) (h : Ready net (d+1) y)
    (budget : net.length≤d+1) (hv : Ready net d v)
    (ha : a<d) (form : y=2^d+2^a) (val : x=y+v) (big : 2^(d+1)<x) :
    Residual 2 (d+1+1) (d+1) x := by
  have cap := hv.capacity (by decide) c
  rcases Nat.eq_or_lt_of_le cap with full|low
  · refine ⟨a,by omega,?_⟩
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    omega
  cases d with
  | zero => omega
  | succ d =>
    have high : 2^d < v := by
      have := Nat.pow_le_pow_right (by decide : 0<2) (show a≤d by omega)
      rw [Nat.pow_succ,Nat.pow_succ] at big
      rw [Nat.pow_succ] at form
      omega
    cases d with
    | zero => simp at low high; omega
    | succ d =>
      have p := power_ge_one (by decide : 2≤2) a
      have large : 2^(d+1+1)<y := by omega
      obtain ⟨sub,cs,less,keep,_⟩ := cull (by decide) c h large
      have vs := keep v hv
      have top : v≤3*2^d := by
        apply Nat.le_of_not_lt
        intro bad
        have close : 2^(d+1+1)<v+(2-1)*2^d := by
          rw [Nat.pow_succ,Nat.pow_succ]
          omega
        have := (band_cost (by decide) cs vs (show d<d+1+1 by omega) close low).2
        omega
      have all (w : Nat) (hw : Ready net (d+1+1) w) (neq : w≠v) : w≤2^(d+1) := by
        apply Nat.le_of_not_lt
        intro hi
        have close : 2^(d+1+1)<v+2^(d+1) := by
          rw [Nat.pow_succ]
          omega
        exact neq (exclusive (by decide) cs vs (Nat.le_refl _) close low (by omega)
          (keep _ hw) hi)
      have one := power_ge_one (by decide : 2≤2) (d+1+1)
      obtain ⟨l,lo,up,sum,old⟩ := h.parents c (by omega)
      have each : ∀ w∈l,w=v := by
        intro w hw
        apply Classical.byContradiction
        intro ne
        have small := all w (old w hw) ne
        obtain ⟨t,s,le,eq⟩ := rest hw
        have others : ∀ z ∈ t, z≤v := by
          intro z hz
          by_cases e : z=v
          · omega
          have := all z (old z (s hz)) e
          omega
        have lim := sum_cap t others
        rw [show t.length=1 by omega,Nat.one_mul] at lim
        rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at big
        rw [Nat.pow_succ] at small
        omega
      have two := uniform_sum each
      rw [show l.length=2 by omega] at two
      rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at big
      rw [Nat.pow_succ,Nat.pow_succ] at form
      have ea : a=d+1 := by
        apply Classical.byContradiction
        intro bad
        have := Nat.pow_le_pow_right (by decide : 0<2) (show a≤d by omega)
        omega
      rw [ea,Nat.pow_succ] at form
      refine ⟨d,by omega,?_⟩
      simp only [Nat.pow_succ]
      omega

/-- Once g≥3, even a single alternative parent no larger than
the previous power prevents the final sum from entering the band. -/
theorem large_boundary (hg : 3≤g) (ha : a<d) (form : y+g^d=g^(d+1)+g^a)
    (bound : x≤(g-1)*y+g^d) (big : (g-1)*g^(d+1)<x) : False := by
  have twice := twice_power (g:=g) (by omega) ha
  have cmp : (g-1)*(g^d-g^a) ≥ 2*(g^d-g^a) :=
    Nat.mul_le_mul_right _ (by omega)
  have eq : g^(d+1)=y+(g^d-g^a) := by omega
  rw [eq,Nat.mul_add] at big
  omega

end FanIn.Tail
