import SuWire
import SuDepthWeight

/-!
The timed witness decorates each physical gate with its actual level.
A value of a given level has at most 2^level occupied bits. A schedule
can be trimmed at any chosen depth by deleting all higher gates.
-/
namespace Shift.Positive

abbrev Plan := List (Gate × Nat)

def Ready (a : Plan) (u d : Nat) : Prop :=
  u%2=1 ∧ (u=1 ∨ ∃ row ∈ a, row.1.val=u ∧ row.2 ≤ d)

inductive Timed (cap : Nat) : Plan → Prop where
  | empty : Timed cap []
  | step {a : Plan} {g : Gate} {d : Nat} (h : Timed cap a)
      (lo : Ready a g.low d) (hi : Ready a g.high d)
      (p : 0 < g.shift) (bound : g.val ≤ cap) :
      Timed cap ((g,d+1) :: a)

theorem Ready.unit (a : Plan) (d : Nat) : Ready a 1 d := ⟨rfl,Or.inl rfl⟩

theorem Ready.has {a : Plan} {u d : Nat} (h : Ready a u d) : Has (a.map Prod.fst) u := by
  rcases h with ⟨odd,e|⟨r,hr,eq,_⟩⟩
  · exact ⟨odd,Or.inl e⟩
  · exact ⟨odd,Or.inr (List.mem_map.mpr ⟨r.1,List.mem_map_of_mem hr,eq⟩)⟩

theorem Ready.mono {a c : Plan} {u d : Nat} (h : Ready a u d) (ac : a ⊆ c) :
    Ready c u d := by
  rcases h with ⟨odd,e|⟨r,hr,eq,le⟩⟩
  · exact ⟨odd,Or.inl e⟩
  · exact ⟨odd,Or.inr ⟨r,ac hr,eq,le⟩⟩

theorem Ready.later {a : Plan} {u d e : Nat} (h : Ready a u d) (de : d ≤ e) :
    Ready a u e := by
  rcases h with ⟨odd,eq|⟨r,hr,eq,le⟩⟩
  · exact ⟨odd,Or.inl eq⟩
  · exact ⟨odd,Or.inr ⟨r,hr,eq,Nat.le_trans le de⟩⟩

theorem Ready.head {a : Plan} {g : Gate} {d : Nat} (ho : g.val%2=1) :
    Ready ((g,d)::a) g.val d :=
  ⟨ho,Or.inr ⟨(g,d), List.mem_cons_self ..,rfl,Nat.le_refl _⟩⟩

theorem Timed.legal {a : Plan} {cap : Nat} (h : Timed cap a) : Legal cap (a.map Prod.fst) := by
  induction h with
  | empty => exact .empty
  | step _ lo hi hp bd ih => exact .step ih lo.has hi.has hp bd

def clip (d : Nat) (a : Plan) := a.filter (fun z => decide (z.2 ≤ d))

theorem Ready.clip {a : Plan} {u d t : Nat} (h : Ready a u d) (ht : d ≤ t) :
    Ready (clip t a) u d := by
  rcases h with ⟨odd,e|⟨r,hr,eq,le⟩⟩
  · exact ⟨odd,Or.inl e⟩
  · exact ⟨odd,Or.inr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.le_trans le ht)⟩,eq,le⟩⟩

theorem Timed.clip {a : Plan} {cap : Nat} (h : Timed cap a) (t : Nat) :
    Timed cap (clip t a) := by
  induction h with
  | empty => exact .empty
  | @step a g d _ lo hi p bd ih =>
    by_cases ht : d+1≤t
    · have dt : d≤t := by omega
      simpa [Shift.Positive.clip,ht] using Timed.step ih (lo.clip dt) (hi.clip dt) p bd
    · simpa [Shift.Positive.clip,ht] using ih

theorem Timed.support {a : Plan} {cap : Nat} (h : Timed cap a) {u d : Nat}
    (r : Ready a u d) : wt u ≤ 2^d := by
  induction h generalizing u d with
  | empty =>
    have e : u=1 := r.2.resolve_right (by simp)
    rw [e,wt_one]
    exact Nat.pow_pos (by decide)
  | @step a g m ok h1 h2 _ _ ih =>
    rcases r with ⟨odd,e|⟨row,mem,eq,le⟩⟩
    · rw [e,wt_one]
      exact Nat.pow_pos (by decide)
    rcases List.mem_cons.mp mem with rfl|sub
    · have low := ih h1
      have high := ih h2
      apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
      dsimp only at eq ⊢
      rw [←eq,Gate.val,Nat.pow_succ]
      have subadd := wt_add g.low (2^g.shift*g.high)
      rw [wt_scale] at subadd
      omega
    · exact ih ⟨odd, Or.inr ⟨row,sub,eq,le⟩⟩

end Shift.Positive
