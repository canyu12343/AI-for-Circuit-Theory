import FsDualLists

/- The jobs match ordinary oldest-first coefficient programs. The lists
   are generated inside Lean, then exported for a byte-level comparison
   against the independently enumerated C++ and Python identifiers. -/
namespace FiniteShift.Transpose
open Order122
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

inductive Job
 | endpoint (indices : List Nat)
 | step (a b : Nat) (rest : Job)
 deriving Repr

def parents (d : Nat) : List (Nat × Nat) :=
  (List.range d).flatMap fun b=>(List.range (b+1)).map (fun a=>(a,b))

def jobs : Nat → Nat → List Job
  | 0,_ => [.endpoint []]
  | n+1,d => ((tails d (n+1)).map Job.endpoint) ++
      (parents d).flatMap (fun p=>(jobs n (d+1)).map (Job.step p.1 p.2))

def Hits (E : Labels) (t : Value) : Job → Labels → Prop
  | .endpoint indices,C => Endpoint E C indices t
  | .step a b rest,C => ∃ h : Phase,
      Hits E t rest (add (atOld C a) (rot h (atOld C b))::C)

variable {E C : Labels} {t : Value} {n : Nat}

theorem end_job (h : End E C n t) : ∃ w∈jobs n C.length, Hits E t w C := by
  obtain ⟨x,y,z,hx,hy,f,e⟩:=h
  obtain ⟨I,m,k⟩:=tail_coverage f
  refine ⟨.endpoint I,?_,endpoint_of hx hy k e⟩
  cases n with
  | zero =>
    rw [tails,List.mem_singleton] at m
    subst I;exact List.mem_cons_self
  | succ n =>
    rw [jobs]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem coverage (h : Scan E t n C) : ∃ w∈jobs n C.length, Hits E t w C := by
  induction n generalizing C with
  | zero => rw [Scan] at h;exact end_job h
  | succ n ih =>
    rw [Scan] at h
    rcases h with e|⟨z,⟨i,j,m,k,e⟩,s⟩
    · exact end_job e
    obtain ⟨w,p,q⟩:=ih s
    let a:=C.length-1-i.val
    let b:=C.length-1-j.val
    have u:(a,b)∈parents C.length := by
      refine List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by unfold b;omega),?_⟩
      exact List.mem_map.mpr ⟨a,List.mem_range.mpr (by unfold a b;omega),rfl⟩
    refine ⟨Job.step a b w,?_,?_⟩
    · rw [jobs]
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,u,List.mem_map.mpr ⟨w,p,rfl⟩⟩)
    rw [Hits]
    refine ⟨k,?_⟩
    rw [show atOld C a=C.get i from old_ref ..,show atOld C b=C.get j from old_ref ..,←e]
    exact q

def Exclusions (E : Labels) (t : Value) (n : Nat) : Prop :=
  ∀ w∈jobs n 1, ¬Hits E t w [1]

theorem no_scan (h : Exclusions E t n) : ¬Scan E t n [1] := by
  intro e
  obtain ⟨w,m,s⟩:=coverage e
  exact h w m s

instance pairDec (E : Labels) (t : Value) : Decidable (PairSum E t) := by
  unfold PairSum;infer_instance
instance tripleDec (E : Labels) (t : Value) : Decidable (TripleSum E t) := by
  unfold TripleSum;infer_instance

def tailDec (E C : Labels) : (I : List Nat) → (x : Value) → Decidable (Tail E C I x)
  | [],x => by rw [Tail];infer_instance
  | i::l,x => by
    rw [Tail]
    letI : ∀ v : Value,Decidable (Tail E C l v) := tailDec E C l
    infer_instance

instance restDec (E C : Labels) (I : List Nat) (x : Value) : Decidable (Rest E C I x) := by
  letI : ∀ l : List Nat, ∀ v : Value,Decidable (Tail E C l v) := tailDec E C
  match I with
  | [] => exact tailDec E C [] _
  | [i] => exact tailDec E C [i] _
  | [i,j] => rw [Rest];split <;> infer_instance
  | [i,j,k] => rw [Rest];split <;> infer_instance
  | i::j::k::p::l => exact tailDec E C (i::j::k::p::l) _

instance endpointDec (E C : Labels) (I : List Nat) (x : Value) :
    Decidable (Endpoint E C I x) := by
  by_cases d:third C I
  · simp only [Endpoint,ite_eq_left d];infer_instance
  simp only [Endpoint,ite_eq_right d];infer_instance

def hitsDec (E : Labels) (x : Value) : (w : Job) → (C : Labels) → Decidable (Hits E x w C)
  | .endpoint I,C => by rw [Hits];infer_instance
  | .step a b w,C => by
    rw [Hits]
    letI : ∀ D : Labels, Decidable (Hits E x w D) := hitsDec E x w
    infer_instance

instance exclusionsDec (E : Labels) (x : Value) (n : Nat) :
    Decidable (Exclusions E x n) := by
  letI : ∀ w : Job, Decidable (Hits E x w [1]) := fun w=>hitsDec E x w [1]
  unfold Exclusions
  infer_instance

def key : Nat → Job → String
  | d,.endpoint l => "/" ++ String.join (l.reverse.map toString) ++ toString d ++ toString d
  | d,.step a b k => toString a ++ toString b ++ key (d+1) k

theorem four_count : (jobs 3 1).length=31 := by decide
theorem five_count : (jobs 4 1).length=275 := by decide

#eval IO.println ("JOBS4 " ++ String.intercalate " " ((jobs 3 1).map (key 0)))
#eval IO.println ("JOBS5 " ++ String.intercalate " " ((jobs 4 1).map (key 0)))
#print axioms four_count
#print axioms five_count
#print axioms coverage
end FiniteShift.Transpose

namespace FiniteShift.Quartic
open Transpose

/-- The only hypotheses are the individual finite searches generated
    by jobs 3 1 and jobs 4 1. Their counts are checked above. -/
theorem quartic_jobs
    (even : Exclusions [0,1,8203,8207,8191] 9001151604744555 3)
    (odd : Exclusions [0,1,4107,4111,4095] 562193955041643 4)
    {N : Nat} (h : cutoff N<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n :=
  dual_exact (no_scan even) (no_scan odd) h n

#print axioms quartic_jobs
end FiniteShift.Quartic
