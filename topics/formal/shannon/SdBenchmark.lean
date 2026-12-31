import SdPopulation

/-! The depth benchmark, a finite certificate for its existence, and
one exceptional set covering every smaller admissible depth at once. -/

namespace Shift.Depth

def Enough (w S t : Nat) : Prop := ∀ j, w-j*S ≤ tail t j

def Benchmark (w S D : Nat) : Prop :=
  Enough w S D ∧ ∀ t < D, ¬ Enough w S t

variable {w S d D W J : Nat}

theorem tail_forced (W J : Nat) : 2^W ≤ tail (W+J) J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← Nat.add_assoc,tail,Nat.succ_sub_one]
    omega

theorem enough_add (hw : w ≤ 2^W) (hj : w ≤ J*S) : Enough w S (W+J) := by
  intro j
  by_cases q : j ≤ J
  · have h := Nat.le_trans hw (tail_forced W J)
    have e := tail_mono (W+J) q
    omega
  have e := Nat.mul_le_mul_right S (show J ≤ j by omega)
  omega

theorem least_enough (ok : Enough w S d) : ∃ D ≤ d, Benchmark w S D := by
  induction d with
  | zero => exact ⟨0,by omega,ok,by intro t lt;omega⟩
  | succ d ih =>
    by_cases prior : Enough w S d
    · obtain ⟨D,le,hD⟩ := ih prior
      exact ⟨D,by omega,hD⟩
    refine ⟨d+1,by omega,ok,?_⟩
    intro t lt q
    apply prior
    have asc : ∀ v, Enough w S v → Enough w S (v+1) := by
      intro v a j
      have := a j
      have g := tail_double v j
      omega
    have le : t ≤ d := by omega
    clear lt prior ih ok
    induction le with
    | refl => exact q
    | step _ ih => exact asc _ ih

theorem benchmark_exists (hw : w ≤ 2^W) (hj : w ≤ J*S) :
    ∃ D ≤ W+J, Benchmark w S D :=
  least_enough (enough_add hw hj)

theorem Benchmark.unique {E : Nat} (p : Benchmark w S D) (q : Benchmark w S E) : D = E := by
  have nd : ¬ D < E := fun h => q.2 D h p.1
  have ne : ¬ E < D := fun h => p.2 E h q.1
  omega

theorem Benchmark.bound (p : Benchmark w S D)
    (hw : w ≤ 2^W) (hj : w ≤ J*S) : D ≤ W+J := by
  exact Nat.le_of_not_gt (fun h => p.2 (W+J) h (enough_add hw hj))

/-- Finite lower bound. The same short list covers all targets
having any circuit of depth at most D-3. The hypothesis 2*D ≤ S
follows, for instance, from 2*(W+J) ≤ S with w ≤ 2^W and w ≤ J*S. -/
theorem Benchmark.exceptions (p : Benchmark w S D)
    (hw : 200 ≤ min w S) (hd : 2*D ≤ S) :
    ∃ xs : List Int, xs.length ≤ 2^(w-min w S/64) ∧
      ∀ x : Int, 0 ≤ x → x < 2^w → x ∉ xs →
        ∀ t, Circuit S t x → D ≤ t+2 := by
  by_cases small : D ≤ 2
  · exact ⟨[],by simp,by intros;omega⟩
  let d := D-3
  have miss : ∃ j, tail (d+2) j < w-j*S := by
    apply Classical.byContradiction
    intro ne
    apply p.2 (d+2) (by unfold d;omega)
    intro j
    exact Nat.le_of_not_gt (fun h => ne ⟨j,h⟩)
  obtain ⟨j,bad⟩ := miss
  have le : 2*d ≤ S := by unfold d;omega
  obtain ⟨xs,sz,all⟩ := exceptional_window (by omega) (.inr le) hw bad
  refine ⟨xs,sz,?_⟩
  intro x lo hi out t c
  have nle : ¬ t ≤ d := fun h => out (all x lo hi t h c)
  unfold d at nle
  omega

theorem Benchmark.net_exceptions (p : Benchmark w S D)
    (hw : 200 ≤ min w S) (hd : 2*D ≤ S) :
    ∃ xs : List Int, xs.length ≤ 2^(w-min w S/64) ∧
      ∀ x : Int, 0 ≤ x → x < 2^w → x ∉ xs →
        ∀ (g : List Wire) (t : Nat), Net S g → Feed g t x → D ≤ t+2 := by
  obtain ⟨xs,sz,all⟩ := p.exceptions hw hd
  exact ⟨xs,sz,fun x lo hi out _ t net f => all x lo hi out t (net.output f)⟩

end Shift.Depth
