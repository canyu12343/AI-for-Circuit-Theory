import CyclicTightAnchor

/-! Recover a private slope from the chosen binary path. -/
namespace Breakpoint.Tight
open RootThree
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

variable {r : List Nat} {u v : Vec Nat} {q s : Int} {L N h B C : Nat}
variable {a b d w : Row}

private theorem lin_sum (r : List Nat) (q : Int) (u a b : Vec Nat) (c d : Int) :
    lin r q u (fun j => a j + b j) (c+d) = lin r q u a c + lin r q u b d := by
  unfold lin
  rw [dot_plus]
  grind only

private theorem lin_pair (r : List Nat) (q s : Int) (u : Vec Nat) (x y : Slot Nat) :
    index r q s u x - index r q s u y =
    lin r q u (fun j => x.d j - y.d j) (x.c-y.c) + (x.e-y.e)*s :=
  (idx_sub r q s u x y).symm

theorem Rates.align (p : Rates r N L u q v) (wide : Wide1 w)
    (foot : Foot r N L u s ∨ Foot r N L u (-s)) :
    ∃ t, ∀ x∈w, ∀ y∈w, (index r N s u x - index r N s u y).natAbs ≤ L →
      index r q t v x = index r q t v y := by
  have choice : ∃ e : Int, (e=1 ∨ e= -1) ∧ Foot r N L u (e*s) := by
    rcases foot with h|h
    · exact ⟨1,.inl rfl,by simpa using h⟩
    exact ⟨-1,.inr rfl,by simpa using h⟩
  obtain ⟨e,unit,f,c,sm,low,high⟩ := choice
  let t := e * lin r q v f c
  have ts : e*t = lin r q v f c := by
    unfold t
    rcases unit with he|he <;> rw [he] <;> omega
  have one (x y : Slot Nat) (hx : x ∈ w) (hy : y ∈ w)
      (which : x.e-y.e = e)
      (near : (index r N s u x - index r N s u y).natAbs ≤ L) :
      index r q t v x = index r q t v y := by
    let a := fun j => x.d j - y.d j
    have box : ∀ j∈r, -1 ≤ a j + f j ∧ a j + f j ≤ 2 := by
      intro j hj
      have := sm j hj
      have := (wide _ hx).2.2 j
      have := (wide _ hy).2.2 j
      unfold a
      omega
    rw [lin_pair,which] at near
    change (lin r N u a (x.c-y.c) + e*s).natAbs ≤ L at near
    have z := p (fun j => a j + f j) (x.c-y.c+c) box
      (by rw [lin_sum]; omega) (by rw [lin_sum]; omega)
    rw [lin_sum] at z
    apply Int.sub_eq_zero.mp
    rw [lin_pair,which,ts]
    exact z
  refine ⟨t,?_⟩
  intro x hx y hy near
  obtain ⟨a1,a2,dx⟩ := wide _ hx
  obtain ⟨b1,b2,dy⟩ := wide _ hy
  have cases : x.e-y.e = e ∨ y.e-x.e = e ∨ x.e-y.e = 0 := by omega
  rcases cases with ex|ey|same
  · exact one x y hx hy ex near
  · exact (one y x hy hx ey (by omega)).symm
  rw [lin_pair,same,Int.zero_mul,Int.add_zero] at near
  apply Int.sub_eq_zero.mp
  rw [lin_pair,same,Int.zero_mul,Int.add_zero]
  apply p _ _ _ (by omega) (by omega)
  intro j _
  have := dx j
  have := dy j
  omega

/-- Lift the parent-to-target equality at a gate. The three labels
    only need to be odd integers at the source. -/
theorem Rates.output (p : Rates r N L u q v) (nd : r.Nodup)
    (ha : Paths r N L u a h B) (hb : Paths r N L u b h B)
    (hd : Paths r N L u d h C) (cap : B+B+C < 2^(L+1))
    (x y : Mult) (s : Int)
    (oa : OddValue (val r N u a)) (ob : OddValue (val r N u b))
    (od : OddValue (val r N u d))
    (eq : x.rat s * val r N u a + y.rat s * val r N u b = val r N u d) :
    ∃ t, Poly.Equal (liftedRow r N u q v d)
      (scaleP (x.asMon s t) (liftedRow r N u q v a) ++
       scaleP (y.asMon s t) (liftedRow r N u q v b)) := by
  have coord : ShiftAt r none := by intro i e; cases e
  let z := bumpRow a x none ++ bumpRow b y none ++ bumpRow d minus none
  have wide : Wide1 z := ((ha.raw.wide x).append (hb.raw.wide y)).append (hd.raw.wide minus)
  have light : ∀ i,window L z Slot.a (index r N s u) i < 2^(L+1) := by
    intro i
    unfold z
    rw [window_append,window_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (ha.charge _ coord nd s _)
      (hb.charge _ coord nd s _)) (hd.charge _ coord nd s _)) cap
  have zero : evalPow z Slot.a (index r N s u)=0 := by
    unfold z
    rw [evalPow_append,evalPow_append,ha.raw.shift_eval _ coord nd,hb.raw.shift_eval _ coord nd,
        hd.raw.shift_eval _ coord nd]
    simp only [pick,eq]
    have mz : minus.rat s = -1 := by simp [Mult.rat,minus]
    rw [mz]
    grind only
  obtain ⟨t,same⟩ := p.align wide (gate_foot nd ha hb hd cap x y oa ob od eq)
  have lift : Poly.Equal (packet z Slot.a (index r N s u) (index r q t v)) [] := by
    intro i
    rw [packet_coeff]
    exact dyadic_split light same zero i
  unfold z at lift
  rw [packet_append,packet_append,ha.raw.shift_poly _ coord nd,hb.raw.shift_poly _ coord nd,
      hd.raw.shift_poly _ coord nd] at lift
  exact ⟨t,cancel_rhs _ _ _ s t lift⟩

end Breakpoint.Tight
