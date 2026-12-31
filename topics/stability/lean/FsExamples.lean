import FsShort

namespace FiniteShift.Seven
open Breakpoint Tiny Short ParitySeven Order122
set_option Elab.async false
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000
variable {N t L : Nat} {l : List Int}


theorem short_rows (N : Nat) :
    Rows N 1 (bank (2^N)) bankRows := by
  unfold bank bankRows
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row,dSeries]
    simp [val,d]
    grind
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row]
    simp [D2,D1,val,dTwo]
    grind
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row]
    simp [D1,val,dOne]
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row,cSeries]
    simp [val,c]
    grind
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row]
    simp [C2,C1,val,cTwo]
    grind
  refine .cons (by unfold Height;decide) ?_ .nil
  rw [at_row]
  simp [C1,val,cOne]

def shortCutoff (N : Nat) := if N%2=0 then 192 else 800

theorem fast_lower {k : Nat} (empty : ¬Order122.Search k t (oneZ::bankRows) (row target))
    (par : N%2=k%2) (s : t≤5)
    (large : Wide t L N) (mass : 1*2^t+2<2^(L+1))
    (r : FreeCut.Run (bank (2^N)) l) (out : T (2^N)∈l) : t<l.length := by
  apply Classical.byContradiction
  intro h
  have rp : Height (row target) 2 ∧ atN (row target) N=(T (2^N):Rat) ∧
      Rows N 1 (bank (2^N)) bankRows := by
    have a:=rows N
    unfold targets at a
    cases a with
    | cons d e _ => exact ⟨d,e,short_rows N⟩
  obtain ⟨d,e,b⟩:=rp
  obtain ⟨q,n,bq,_,W,C,len,_,a⟩:=live_cut r out (supplied b (by decide)) d e (by omega)
    s large mass
  exact empty (search_of_chain n (Nat.le_trans bq (cap_small (Nat.le_refl 5) s)) par C len a)


theorem fast_two (one : Seed) (two : EvenSeed) (h : shortCutoff N<N) : NoShorter N := by
  intro l r x
  unfold shortCutoff at h
  unfold Limit
  split
  next e =>
    rw [ite_eq_left e] at h
    exact fast_lower (L:=4) (even_probe two) (by omega) (by decide)
      (show Wide 4 4 N from ⟨by omega,by rw [show 4*Tight.shortCube (4+1)=192 by decide];omega⟩) (by decide) r x
  next e =>
    rw [ite_eq_right e] at h
    exact fast_lower (L:=5) (odd_probe one) (by omega) (by decide)
      (show Wide 5 5 N from ⟨by omega,by rw [show 5*Tight.shortCube (5+1)=800 by decide];omega⟩) (by decide) r x

theorem short_exact (one : Seed) (two : EvenSeed) (h : shortCutoff N<N) (k : Nat) :
    FreeCut.Cost (targets (2^N)) k ↔ (if N%2=0 then 11 else 12)≤k :=
  any_exact (by unfold shortCutoff at h;split at h <;> omega) (fast_two one two h) k

#print axioms short_exact
end FiniteShift.Seven


namespace FiniteShift.Quartic
open Short Breakpoint RootThree Tiny Order122
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

variable {N n k t : Nat} {l : V}


theorem no_fast_run (empty : ¬Search k t) (par : N%2=k%2)
    (steps : t≤5) (large : Wide t 9 N)
    (r : FreeCut.Run (bank (2^N)) l) (out : T (2^N)∈l) : t<l.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨d,e⟩:=goal_row N
  have wt : 15*2^t+363<2^10 := by
    have a:2^t≤(2:Nat)^5:=Nat.pow_le_pow_right (by decide) steps
    omega
  obtain ⟨q,n,b,_,W,C,len,_,a⟩:=live_cut r out (supplied (bank_rows N) (by decide))
    d e (by omega) steps large wt
  exact empty (search_of_chain n (Nat.le_trans b (cap_small (Nat.le_refl 5) steps)) par C len a)

def shortCutoff (N : Nat) := if N%2=0 then 432 else 1440

theorem short_lower (even : ¬Search 12 4) (odd : ¬Search 11 5)
    (h : shortCutoff N<N) (c : Gap.Circuit l) (o : Gap.Outputs (targets (2^N)) l) :
    budget N ≤ l.length := by
  have n2 : 2≤N:=by unfold shortCutoff at h;split at h <;> omega
  obtain ⟨m,a⟩:=List.nodup_cons.mp (distinct (FreeCut.two_mono n2))
  obtain ⟨g,b⟩:=List.nodup_cons.mp a
  have nd : (1::bank (2^N)).Nodup :=
    List.nodup_cons.mpr ⟨fun e=>m (List.mem_cons_of_mem _ e),b⟩
  have sep : ∀ x∈[T (2^N)],x∉1::bank (2^N) := by
    intro x e
    rw [List.mem_singleton] at e
    subst x
    intro y
    rcases List.mem_cons.mp y with f|f
    · exact m (List.mem_cons.mpr (.inl f.symm))
    exact g f
  obtain ⟨r,has,len⟩:=FreeCut.cut (E:=bank (2^N)) (T:=[T (2^N)]) c o nd sep
  have out:=has List.mem_cons_self
  rw [show (bank (2^N)).length=3 by rfl] at len
  unfold budget
  unfold shortCutoff at h
  split
  next u =>
    rw [ite_eq_left u] at h
    have :=no_fast_run even (N:=N) (by omega) (by decide) (show Wide 4 9 N from ⟨by omega,by rw [show 9*Tight.shortCube (4+1)=432 by decide];omega⟩) r out
    omega
  next u =>
    rw [ite_eq_right u] at h
    have :=no_fast_run odd (N:=N) (by omega) (by decide) (show Wide 5 9 N from ⟨by omega,by rw [show 9*Tight.shortCube (5+1)=1440 by decide];omega⟩) r out
    omega

theorem short_abstract (even : ¬Search 12 4) (odd : ¬Search 11 5)
    (h : shortCutoff N<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n := by
  constructor
  · rintro ⟨l,c,o,len⟩
    exact Nat.le_trans (short_lower even odd h c o) len
  intro a
  have n2 : 2≤N:=by unfold shortCutoff at h;split at h <;> omega
  obtain ⟨l,c,o,len⟩:=upper n2
  exact ⟨l,c,o,Nat.le_trans len a⟩

theorem short_exact
    (even : ¬Back [0,1,8203,8207,8191] 4 [9001151604744555])
    (odd : ¬Back [0,1,4107,4111,4095] 5 [562193955041643])
    {N : Nat} (h : shortCutoff N<N) (n : Nat) :
    FreeCut.Cost (targets (2^N)) n ↔ (if N%2=0 then 8 else 9)≤n := by
  refine short_abstract ?_ ?_ h n
  · intro hit
    apply even
    rw [show (9001151604744555:Value)=label 12 goal by decide]
    apply visit_back (show Order122.Visit (label 12 goal) 4 (inputs.map (label 12)) from hit)
    rw [show inputs.map (label 12)=[1,8203,8207,8191] by decide]
    exact fun _ a=>List.mem_cons_of_mem _ a
  intro hit
  apply odd
  rw [show (562193955041643:Value)=label 11 goal by decide]
  apply visit_back (show Order122.Visit (label 11 goal) 5 (inputs.map (label 11)) from hit)
  rw [show inputs.map (label 11)=[1,4107,4111,4095] by decide]
  exact fun _ a=>List.mem_cons_of_mem _ a

#print axioms short_exact
end FiniteShift.Quartic
