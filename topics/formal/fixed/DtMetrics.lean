import DtRank

namespace Fixed.Two
open Build

variable {w d k p r : Nat} {P : Plan} {A : Labels} {ts : List Int} {x y z : Int}

private theorem charged (w : Nat) (ts : List Int) :
    charge w (ts.filter (fun t => 0<q w t)) = charge w ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases u : 0<q w t
    · simp [u,ih]
    have e := Nat.eq_zero_of_not_pos u
    simp [e,ih]

/-- The optimal envelope for charges of any k different requests.
    See exact_charge for the reverse inequality at the level of lists. -/
theorem charge_envelope (nd : ts.Nodup) (a : ∀ t∈ts, Ask w t) (le : ts.length≤k) :
    charge w ts≤envelope w k := by
  rw [←charged w ts]
  apply ranked_bound (nd.sublist List.filter_sublist)
  · exact fun t m => a t (List.mem_filter.mp m).1
  · exact fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  exact Nat.le_trans (List.filter_sublist.length_le) le

theorem top_envelope (nd : ts.Nodup) (a : ∀ t∈ts, Ask w t) (k : Nat) :
    top w k ts≤envelope w k := by
  obtain ⟨l,d,s,h,e⟩ := top_attained nd k w
  rw [←e]
  exact charge_envelope d (fun t m => a t (s m)) h

/-- Actual operand before addition, and actual numerator before exact
    division, are each bounded by 2^(d+1)+2. -/
structure Row (d p r : Nat) (x y z : Int) : Prop where
  operation : EqAt p r x y z
  shifted : 2^p*x≤2^(d+1)+2
  numerator : 2^r*z≤2^(d+1)+2

structure Hardware (d : Nat) (x y z : Int) : Prop where
  safe : Safe d x y z
  concrete : ∃ p r, p+r≤d ∧ (Row d p r x y z ∨ Row d p r y x z)

theorem actual (px : Odd x) (py : Odd y) (pz : Odd z)
    (cx : x≤2^d+1) (cy : y≤2^d+1) (cz : z≤2^d+1)
    (hp : p≤d) (hr : r≤d) (g : EqAt p r x y z) :
    p+r≤d ∧ Row d p r x y z := by
  have a := px.pos
  have b := py.pos
  have c := pz.pos
  have u := one_zero py g
  refine ⟨by omega,g,?_,?_⟩
  all_goals
    rw [Int.pow_succ]
    unfold EqAt at g
    rcases u with rfl|rfl
    · simp only [Int.pow_zero,Int.one_mul] at g ⊢
      omega
    · simp only [Int.pow_zero,Int.one_mul] at g ⊢
      omega

theorem Safe.hardware (g : Safe d x y z) (cx : x≤2^d+1) (cy : y≤2^d+1) :
    Hardware d x y z := by
  refine ⟨g,?_⟩
  rcases g.shifts with ⟨p,r,b,l,e|e⟩
  · have h := actual g.real.fst g.real.snd g.real.out cx cy g.mag b l e
    exact ⟨_,_,h.1,.inl h.2⟩
  have h := actual g.real.snd g.real.fst g.real.out cy cx g.mag b l e
  exact ⟨_,_,h.1,.inr h.2⟩

theorem Run.hardware (a : Run P A (Safe d)) : Run P A (Hardware d) := by
  have b : (1:Int)≤2^d+1 := by have := pos d;omega
  have f : ∀ i, i≤P.n → A.first i≤2^d+1 := by
    intro i p
    by_cases z : i=0
    · rw [z,a.root]
      exact b
    exact (a.first i (by omega) p).mag
  exact ⟨a.root,fun i h u => (a.first i h u).hardware b b,
    fun j h => (a.last j h).hardware (f _ (P.valid j h).1) (f _ (P.valid j h).2)⟩

theorem Feasible.hardware (a : Feasible P (Safe d) ts) : Feasible P (Hardware d) ts := by
  obtain ⟨A,r,h⟩ := a
  exact ⟨A,r.hardware,h⟩

#print axioms top_envelope
#print axioms Feasible.hardware
end Fixed.Two
