import FsQuartic

/- A second statement of the finite boundary, closer to the atlas4
   checkers. Every chosen gate is used. Terminal doubling with inverse
   powers pads any short run to the prescribed exact size. -/
namespace FiniteShift.Order122
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {E R Z : List Value} {n t : Nat} {target : Value}

/-- Demands are read backwards. One gate supplies a currently required
    value. The next stage must provide its two parents and all remaining
    demands. Equal demands may use the same supplier. -/
def Back (E : List Value) : Nat → List Value → Prop
  | 0,needs => ∀ x∈needs,x∈E
  | n+1,needs => ∃ a b : Value, ∃ i j : Fin 122,
      step i j a b∈needs ∧
      Back E n (a::b::needs.filter (fun x=>x≠step i j a b))

def decideBack (E : List Value) : (n : Nat) → (Z : List Value) → Decidable (Back E n Z)
  | 0,Z => by rw [Back];infer_instance
  | n+1,Z => by
    rw [Back]
    letI : ∀ z : List Value,Decidable (Back E n z) := decideBack E n
    infer_instance

theorem half_gate (x : Value) : step 121 121 x x=x := by
  have e : (2:Int)^121*x.val+2^121*x.val=base*x.val := by
    have u : (2:Int)^121+2^121=base := by decide
    rw [←Int.add_mul,u]
  change rem modulus ((2:Int)^121*x.val+2^121*x.val)=x
  rw [e]
  have b : rem modulus (base*x.val)=rem modulus x.val := by
    apply rem_ext
    rw [Int.mul_emod,cycle,Int.one_mul,Int.emod_emod]
  rw [b,rem_id]

theorem padding (n : Nat) (live : Z≠[]) (has : Z⊆E) : Back E n Z := by
  induction n generalizing Z with
  | zero => rw [Back];exact fun _ m=>has m
  | succ n ih =>
    obtain ⟨x,m⟩:=List.exists_mem_of_ne_nil Z live
    rw [Back]
    refine ⟨x,x,121,121,by rw [half_gate];exact m,ih (by simp) ?_⟩
    intro y h
    apply has
    rcases List.mem_cons.mp h with rfl|h
    · exact m
    rcases List.mem_cons.mp h with rfl|h
    · exact m
    exact (List.mem_filter.mp h).1

theorem trim {E' : List Value} (run : Run E R) (env : E⊆E') (live : Z≠[])
    (has : Z⊆R++E) (len : R.length≤n) : Back E' n Z := by
  induction run generalizing n Z with
  | start =>
    have h:Z⊆E:=by simpa using has
    exact padding n live (List.Subset.trans h env)
  | @push u v R r hu hv i j ih =>
    rw [List.length_cons] at len
    by_cases hit:step i j u v∈Z
    · cases n with
      | zero => omega
      | succ n =>
        rw [Back]
        refine ⟨u,v,i,j,hit,ih (by simp) ?_ (by omega)⟩
        intro y m
        rcases List.mem_cons.mp m with rfl|m
        · exact hu
        rcases List.mem_cons.mp m with rfl|m
        · exact hv
        obtain ⟨a,b⟩:=List.mem_filter.mp m
        exact (List.mem_cons.mp (has a)).resolve_left (of_decide_eq_true b)
    apply ih live _ (by omega)
    intro y m
    exact (List.mem_cons.mp (has m)).resolve_left fun e=>hit (e ▸ m)

theorem visit_run (hit : Visit target t (R++E)) (run : Run E R) :
    ∃ S,Run E S ∧ S.length≤R.length+t ∧ target∈S++E := by
  induction t generalizing R with
  | zero =>
    rw [Visit] at hit
    exact ⟨R,run,by omega,hit⟩
  | succ t ih =>
    rw [Visit] at hit
    rcases hit with h|⟨a,b,i,j,h⟩
    · obtain ⟨S,r,l,o⟩:=ih h run
      exact ⟨S,r,by omega,o⟩
    have r:=Run.push run (List.get_mem (R++E) a) (List.get_mem (R++E) b) i j
    obtain ⟨S,r',l,o⟩:=ih (by exact h) r
    rw [List.length_cons] at l
    exact ⟨S,r',by omega,o⟩

theorem visit_back {E' : List Value} (hit : Visit target t E) (env : E⊆E') :
    Back E' t [target] := by
  obtain ⟨R,r,l,m⟩:=visit_run (R:=[]) (E:=E) hit .start
  exact trim r env (by simp) (by simpa using m) (by simpa using l)

theorem back_run (h : Back E n Z) :
    ∃ R, Run E R ∧ R.length=n ∧ Z⊆R++E := by
  induction n generalizing Z with
  | zero =>
    rw [Back] at h
    exact ⟨[],.start,rfl,fun _ m=>h _ m⟩
  | succ n ih =>
    rw [Back] at h
    obtain ⟨u,v,i,j,_,p⟩:=h
    obtain ⟨R,r,l,g⟩:=ih p
    have a:=g List.mem_cons_self
    have b:=g (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨_,.push r a b i j,by simp [l],?_⟩
    intro x m
    by_cases e:x=step i j u v
    · exact List.mem_cons.mpr (.inl e)
    have s:=g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨m,decide_eq_true e⟩)))
    exact List.mem_cons_of_mem _ s

theorem back_iff : Back E n [target] ↔ Visit target n E := by
  constructor
  · intro h
    obtain ⟨R,r,l,m⟩:=back_run h
    have hit : Visit target 0 (R++E) := by rw [Visit];exact m List.mem_cons_self
    simpa [l] using rewind r hit
  exact fun h=>visit_back h (List.Subset.refl E)

#print axioms trim
#print axioms back_iff
end FiniteShift.Order122

namespace FiniteShift.Quartic
open Order122
set_option Elab.async false
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000

/-- Exact used gate counts, explicit numerical inputs, and zero available.
    The two hypotheses match the outside exclusion problems. -/
theorem exact_from_trimmed
    (even : ¬Back [0,1,8203,8207,8191] 4 [9001151604744555])
    (odd : ¬Back [0,1,4107,4111,4095] 5 [562193955041643])
    {N : Nat} (h : cutoff N<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n := by
  refine sharp_exact ?_ ?_ h n
  · intro hit
    apply even
    rw [show (9001151604744555:Value)=label 12 goal by decide]
    apply visit_back (show Visit (label 12 goal) 4 (inputs.map (label 12)) from hit)
    rw [show inputs.map (label 12)=[1,8203,8207,8191] by decide]
    exact fun _ a=>List.mem_cons_of_mem _ a
  intro hit
  apply odd
  rw [show (562193955041643:Value)=label 11 goal by decide]
  apply visit_back (show Visit (label 11 goal) 5 (inputs.map (label 11)) from hit)
  rw [show inputs.map (label 11)=[1,4107,4111,4095] by decide]
  exact fun _ a=>List.mem_cons_of_mem _ a

#print axioms exact_from_trimmed
end FiniteShift.Quartic
