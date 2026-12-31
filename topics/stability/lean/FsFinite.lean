import FsSeven

/- An explicitly finite version of the four premises. Visit has only
   finite parent indices, finite rotation indices and sign bits. No
   completeness property of a graph generator is assumed in Lean. -/
namespace FiniteShift
open Breakpoint RootThree
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

variable {p : Nat} [NeZero p] {E l : List (State p)} {goal : State p} {n : Nat}

def Visit (goal : State p) : Nat → List (State p) → Prop
  | 0, e => ∃ i : Fin e.length, Matches (e.get i) goal
  | n+1, e => Visit goal n e ∨
      ∃ a b : Fin e.length, ∃ s t : Bool, ∃ i j : Fin p,
        Visit goal n (op s t i j (e.get a) (e.get b)::e)

instance decMatches (u v : State p) : Decidable (Matches u v) := by
  unfold Matches
  infer_instance

def decideVisit (g : State p) : (k : Nat) → (e : List (State p)) → Decidable (Visit g k e)
  | 0, e => by rw [Visit]; infer_instance
  | k+1, e => by
    rw [Visit]
    letI : ∀ z : List (State p), Decidable (Visit g k z) := decideVisit g k
    infer_instance

theorem Visit.mono {d : Nat} (hit : Visit goal n E) (le : n≤d) : Visit goal d E := by
  induction d with
  | zero =>
    have h:n=0 := by omega
    subst n
    exact hit
  | succ d ih =>
    by_cases h:n=d+1
    · subst n;exact hit
    rw [Visit]
    exact .inl (ih (by omega))

omit [NeZero p] in
private theorem swap_mem {x : State p} (m : x∈E++l) : x∈l++E :=
  List.mem_append.mpr (List.mem_append.mp m).symm

theorem Run.rewind (run : Run E l) (hit : Visit goal n (l++E)) :
    Visit goal (l.length+n) E := by
  induction run generalizing n with
  | root => simpa using hit
  | @step l u v r hu hv s t i j ih =>
    obtain ⟨a,ea⟩:=List.mem_iff_get.mp (swap_mem hu)
    obtain ⟨b,eb⟩:=List.mem_iff_get.mp (swap_mem hv)
    have h : Visit goal (n+1) (l++E) := by
      rw [Visit]
      refine .inr ⟨a,b,s,t,i,j,?_⟩
      rw [ea,eb]
      exact hit
    rw [List.length_cons,show l.length+1+n=l.length+(n+1) by omega]
    exact ih h

theorem Visit.realize (hit : Visit goal n (l++E)) (run : Run E l) :
    Witness E goal (l.length+n) := by
  induction n generalizing l with
  | zero =>
    rw [Visit] at hit
    obtain ⟨i,m⟩:=hit
    exact ⟨l,by omega,run,_,swap_mem (List.get_mem _ i),m⟩
  | succ n ih =>
    rw [Visit] at hit
    rcases hit with h|⟨a,b,s,t,i,j,h⟩
    · obtain ⟨u,len,r,ok⟩:=ih h run
      exact ⟨u,by omega,r,ok⟩
    have r:=Run.step run (swap_mem (List.get_mem (l++E) a))
      (swap_mem (List.get_mem (l++E) b)) s t i j
    obtain ⟨u,len,r',ok⟩:=ih (by exact h) r
    rw [List.length_cons] at len
    exact ⟨u,by omega,r',ok⟩

theorem visit_iff : Visit goal n E ↔ Witness E goal n := by
  constructor
  · intro h
    have g : Visit goal n ([]++E) := h
    simpa using g.realize (.root (E:=E))
  rintro ⟨l,le,r,u,m,eq⟩
  obtain ⟨i,e⟩:=List.mem_iff_get.mp (swap_mem m)
  have h : Visit goal 0 (l++E) := by
    rw [Visit]
    exact ⟨i,by rw [e];exact eq⟩
  exact (r.rewind h).mono (by omega)

namespace Seven
open ParitySeven

def Search (p : Nat) [NeZero p] (e steps : Nat) : Prop :=
  Visit (image p e (row target)) steps (origin p::bankRows.map (image p e))

instance decSearch (p : Nat) [NeZero p] (e steps : Nat) :
    Decidable (Search p e steps) :=
  decideVisit _ _ _

def NoHits : Prop :=
  ¬ Search 43 0 4 ∧ ¬ Search 53 0 4 ∧ ¬ Search 43 1 5 ∧ ¬ Search 53 1 5

theorem noHits_iff : NoHits ↔ FourChecks := by
  simp only [NoHits,FourChecks,Search,Excluded,visit_iff]

theorem exact_if_no_hits (checked : NoHits) {N : Nat} (h : 26880<N) (budget : Nat) :
    FreeCut.Cost (targets (2^N)) budget ↔ (if N%2=0 then 11 else 12)≤budget :=
  exact_cost (noHits_iff.mp checked) h budget

theorem append_bank {B L : V} (r : FreeCut.Run B L) (c : Gap.Circuit B) :
    Gap.Circuit (L++B) := by
  induction r with
  | start => exact c
  | @step a b x l r ha hb gate pos odd ih =>
    have keep (z : Int) (m : z∈1::B ∨ z∈l) : z∈1::(l++B) := by
      simp only [List.mem_cons,List.mem_append] at *
      grind only
    exact .push ih (keep _ ha) (keep _ hb) gate pos odd

/-- This discharges the original unbounded-shift premise of McExact
    from the four explicitly finite, characteristic-three problems. -/
theorem noShorter (checked : NoHits) {N : Nat} (h : 26880<N) :
    ParitySeven.NoShorter N := by
  dsimp only [ParitySeven.NoShorter]
  intro l r m
  have c:=append_bank r (bankOK (N:=N) (by omega) rfl)
  have out : Gap.Outputs (targets (2^N)) (l++bank (2^N)) := by
    intro t ht
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp ht with rfl|j
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ j
  have b:=(exact_if_no_hits checked h _).mp ⟨_,c,out,Nat.le_refl _⟩
  rw [List.length_append,show (bank (2^N)).length=6 by rfl] at b
  unfold Limit
  split <;> split at b <;> omega

#print axioms visit_iff
#print axioms exact_if_no_hits
#print axioms noShorter
end Seven
end FiniteShift
