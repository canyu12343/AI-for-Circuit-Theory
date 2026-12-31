import MCFallback
import Cap

namespace Safe.Dyad
open Gap
variable {w k n W : Nat} {a b z : Int} {l T : List Int}

theorem sc_bound (sa : 0<a) (sb : 0<b ∧ b<2^W) (sz : 0<z ∧ z<2^W)
    (e : Sc a b z) : Shift (·≤W) a b z := by
  obtain ⟨q,pos,eq⟩ := e
  refine ⟨q,pos,?_,eq⟩
  by_cases le : q≤W
  · exact le
  have min := pow_le (show W+1≤q by omega)
  rw [Int.pow_succ] at min
  have pa := pow_pos q
  have big := Int.mul_le_mul_of_nonneg_left (by omega : 1≤a) (by omega : (0:Int)≤2^q)
  omega

theorem cap (hw : 1≤W) (c : Circuit l) (fit : Fits W l) :
    Capped W (·≤W) l := by
  induction c with
  | root => exact .root
  | @push a b z xs prev ha hb g p o ih =>
    obtain ⟨lim,tail⟩ := List.forall_mem_cons.mp fit
    have small (u : Int) (hu : u∈1::xs) : 0<u ∧ u<2^W := by
      refine ⟨(pool prev hu).1,?_⟩
      rcases List.mem_cons.mp hu with e|mem
      · have := pow_le hw;omega
      exact tail u mem
    have sa := small a ha
    have sb := small b hb
    refine .push (ih tail) ha hb ?_ p o
    rcases g with e|e|e
    · exact .inl (sc_bound sa.1 sb ⟨p,lim⟩ e)
    · exact .inr (.inl (sc_bound sb.1 sa ⟨p,lim⟩ e))
    · exact .inr (.inr (sc_bound p sa sb e))

/-- Simultaneous normalized shift and fundamental caps, for any budget. -/
theorem finite_shift_iff (w k n : Nat) (T : List Int) (hw : 1≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T) (budget : n≤T.length+k) :
    FeasibleWith T (width w k) (width w k) (·≤width w k) n ↔
      ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,out,_,le⟩
    exact ⟨l,c.circuit,out,le⟩
  intro free
  obtain ⟨l,c,out,f,le⟩ := (finite_iff w k n T hw nd no1 fit budget).mpr free
  exact ⟨l,cap (Nat.le_trans hw (w_le _ _)) c f,out,f,le⟩

theorem unconditional (w : Nat) (T : List Int) (hw : 1≤w) (nd : T.Nodup)
    (no1 : 1∉T) (ok : ValidInput w T) :
    let W := width w (fallbackExtra w T.length)
    ∃ l, Capped W (·≤W) l ∧ Outputs T l ∧ Fits W l ∧
      ∀ m, Circuit m → Outputs T m → l.length≤m.length := by
  obtain ⟨l,c,out,f,best⟩ := total w T hw nd no1 ok
  exact ⟨l,cap (Nat.le_trans hw (w_le _ _)) c f,out,f,best⟩

#print axioms finite_shift_iff
#print axioms unconditional
end Safe.Dyad
