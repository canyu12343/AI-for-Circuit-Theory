import FzClose
namespace Fixed.Ratios.Track
open Four.Power

theorem min_shift (P : Label) {d : Nat}
    (h : Track (-(2^d * P.value)) P.need) : d = 0 := by
  obtain ⟨l,f,g,w,k,u,mu,low⟩ := h
  obtain ⟨ys,eq⟩ := P.spaced.first
  have list : P.bits=0::ys := eq
  have sz := P.length
  have ord := P.ordered
  change score 0 l = 2^f*(-(2^d*binary P.bits)) at w
  rw [list] at ord sz w
  rw [Int.mul_neg,←Int.mul_assoc,←Int.pow_add] at w
  have short : P.need ≤ 64 := by cases P <;> decide
  have z := Budget.low_exact g w ord (by omega) (by omega) u mu
  omega

/-- A saturated initial slot cannot have an even label. -/
theorem tight (P : Label) (b : Bool) {d : Nat}
    (h : Track (times b d P.value) P.need) : d=0 := by
  cases b
  · exact min_shift P h
  · exact min_shift P h.negative

end Fixed.Ratios.Track

namespace Fixed.Probes
open Ratios Four.Power

def Tree.ordinary : Tree → Prop
  | .one => True
  | .fork z l r => l.ordinary ∧ r.ordinary ∧ Plain l.value r.value z

theorem Tree.track {t : Tree} (h : t.ordinary) : Track t.value t.leaves := by
  induction t with
  | one => exact Track.one
  | fork z l r ih jh => exact Track.gate h.2.2 (ih h.1) (jh h.2.1)

variable {m : Nat} {N : Net m}

theorem Net.locked (L : N.Realizes) (i : Fin 7) (tree : (N.trees i).ordinary) :
    ∃ P : Label, P.need = (name i.val).need ∧ (N.atTree i=P.value ∨ N.atTree i= -P.value) := by
  obtain ⟨_,f,_,h⟩ := L.connect.toObserved.recover
  let j : Assignment.Slot m := ⟨i.val,by omega⟩
  obtain ⟨need,b,d,e⟩ := h j
  have a : L.connect.inspected j = N.atTree i := by
    change N.inspected j = _
    unfold Net.inspected
    simp [j,i.isLt,Net.atTree]
  rw [a] at e
  have t : Track (N.atTree i) (name (f j).val).need := by
    rw [sizes,need,←sizes]
    change Track (N.trees i).value (name i.val).need
    rw [←L.count]
    exact Tree.track tree
  rw [e] at t
  have g := Track.tight _ b t
  refine ⟨name (f j).val,by rw [sizes,need,←sizes],?_⟩
  cases b <;> simp [e,times,g]

theorem Net.initialBound (L : N.Realizes) (i : Fin 7) (tree : (N.trees i).ordinary) :
    (N.atTree i).natAbs < 2^Build.reserve := by
  obtain ⟨P,_,h|h⟩ := Net.locked L i tree
  · rw [h];exact Build.reserve_value _
  · rw [h,Int.natAbs_neg];exact Build.reserve_value _

theorem Net.smallBound (L : N.Realizes) (i : Fin 7) (h : i.val < 3)
    (tree : (N.trees i).ordinary) :
    (N.atTree i).natAbs < 2^15872000004 := by
  obtain ⟨P,e,a⟩ := Net.locked L i tree
  have n : (name i.val).need=3 := by unfold name;split <;> simp [Label.need] <;> grind
  have room : Build.room P.exps ≤ 15872000004 := by
    rw [n] at e
    cases P <;> simp [Label.need] at e <;> decide
  have fit : Build.Fits 15872000004 P.total := by
    rw [←P.exps_weight]
    exact (Build.room_ok _).widen room
  have val := fit.of_rep (Build.repLabel P)
  rcases a with a|a
  · rw [a];exact val
  · rw [a,Int.natAbs_neg];exact val

/-- No bound whatsoever on the shifts inside the three small trees.
    The only bound is on the incoming shifts at X_m itself. -/
def Net.LastOnly (N : Net m) (k : Nat) :=
  (N.trees 0).ordinary ∧ (N.trees 1).ordinary ∧ (N.trees 2).ordinary ∧
  Within k (N.atTree 0) (N.nextSide (m-1)) (N.X m)

private theorem lastArithmetic (n k w : Nat)
    (h : n ≤ 3 * (max (w+(k+1)) 12800000002 + 12800000002)+4)
    (a : w=15872000004) : n ≤ 3*k+86016000025 := by
  rw [Nat.max_eq_left (by omega : 12800000002 ≤ w+(k+1))] at h
  rw [a,show 15872000004+(k+1)+12800000002 = k+(15872000004+1+12800000002) by ac_rfl,
    Nat.mul_add,Nat.add_assoc] at h
  exact h

private theorem lastAux {w k : Nat} (L : N.Realizes) (hm : 2 ≤ m)
    (a : (N.atTree 0).natAbs < 2^w) (b : (N.atTree 1).natAbs < 2^w)
    (c : (N.atTree 2).natAbs < 2^w)
    (d : Within k (N.atTree 0) (N.nextSide (m-1)) (N.X m))
    (e : w=15872000004) : 2^m ≤ 3*k+86016000025 := by
  have g := d.bounded a (by unfold Net.nextSide;split <;> assumption)
  exact lastArithmetic _ _ _ (Net.forced L hm g) e

theorem Net.lastForced {k : Nat} (L : N.Realizes) (hm : 2 ≤ m)
    (u : N.LastOnly k) : 2^m ≤ 3*k+86016000025 := by
  obtain ⟨a,b,c,d⟩ := u
  have p := Net.smallBound L 0 (by decide) a
  have q := Net.smallBound L 1 (by decide) b
  have r := Net.smallBound L 2 (by decide) c
  exact lastAux (w:=15872000004) L hm p q r d rfl

#print axioms Net.lastForced
end Fixed.Probes
