import QfTight
import CyclicSharperExact
import CyclicSharperLimit

/- Transfer at the stronger valuation threshold. No finite
   exclusions, bounds on the degree, or particular graph are used. -/
namespace Breakpoint.Onset
open RootThree Project
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
variable {W : List PolyZ} {N N' M k j : Nat} {A B a b : PolyZ→Int}

abbrev onset := Sharper.Exact.general_onset

def factor (j : Nat) := if j=4 then 222 else Sharper.factor j

theorem product (k M : Nat) : onset k M = Tight.mark k M * factor k := by
  unfold onset Sharper.Exact.general_onset factor
  split
  · subst k
    rw [Sharper.Exact.onset,Nat.mul_comm]
  exact rfl

theorem factor_mono (le : j≤k) : factor j ≤ factor k := by
  have mono : ∀ {p q : Nat}, p≤q → Sharper.factor p ≤ Sharper.factor q := by
    intro p q d
    unfold Sharper.factor
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.mul_le_mul_left 2 (Tight.box_mono d)) (Nat.le_max_left _ _),
      Nat.le_trans (Sharper.spike_mono (Nat.succ_le_succ d)) (Nat.le_max_right _ _)⟩
  by_cases n : j=k
  · rw [n];exact Nat.le_refl _
  unfold factor
  split
  · rename_i e
    subst j
    rw [ite_eq_right (Ne.symm n)]
    exact Nat.le_trans (by decide : 222≤Sharper.factor 4) (mono le)
  split
  · rename_i t
    subst k
    exact Nat.le_trans (mono (by omega : j≤3)) (by decide)
  exact mono le

theorem onset_mono (le : j≤k) (M : Nat) : onset j M≤onset k M := by
  rw [product,product]
  exact Nat.mul_le_mul (Tight.mark_mono le M) (factor_mono le)

theorem transfer_witness (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1≤M) (large : onset k M<N) (c : demand W a k) :
    ∃ u : Nat, 0<u ∧ u≤Tight.box k ∧ ∀ N' b, Valid W N' b →
      (u:Int) ∣ (N':Int)-(N:Int) → demand W b k := by
  obtain ⟨q,qn,bq,G,f,n,o⟩ := Sharper.Exact.general_program h bound m large c
  exact ⟨q.natAbs,Int.natAbs_pos.mpr qn,bq,fun _ _ h' d =>
    f.transfer n o h' (Int.natAbs_dvd.mp d)⟩

theorem period_pos (k : Nat) : 0 < Tight.period k := lc_pos _

theorem budget_propagates (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W, Height p M) (m : 1≤M) (large : onset k M<N)
    (shift : (Tight.period k:Int) ∣ (N':Int)-(N:Int)) (c : demand W a k) : demand W b k := by
  obtain ⟨u,p,bq,go⟩ := transfer_witness h bound m large c
  exact go N' b h' (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (lc_cover p bq)) shift)


theorem general_minimum (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset k M<N) (le : Breakpoint.extra W A≤k)
    (shift : (Tight.period k:Int)∣(N':Int)-(N:Int)) : Breakpoint.extra W B≤Breakpoint.extra W A := by
  have e := Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Tight.period_divides le)) shift
  exact (v.demand _).mp (budget_propagates h v bound m
    (Nat.lt_of_le_of_lt (onset_mono le M) large) e ((h.demand _).mpr (Nat.le_refl _)))

theorem optimum_periodic (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset (easyExtra W) M<N) (late : onset (easyExtra W) M<N')
    (shift : (Tight.period (easyExtra W):Int)∣(N':Int)-(N:Int)) :
    minimum (W.map A)=minimum (W.map B) := by
  have rev:(Tight.period (easyExtra W):Int)∣(N:Int)-(N':Int):=by
    rw [←Int.neg_sub];exact Int.dvd_neg.mpr shift
  rw [h.minimum_eq,v.minimum_eq]
  have:=general_minimum h v bound m large h.easy shift
  have:=general_minimum v h bound m late v.easy rev
  omega

/-- A one-sided small modulus, sometimes far below the common period. -/
theorem local_modulus (h : Valid W N A)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset (Breakpoint.extra W A) M<N) :
    ∃ r : Nat,0<r ∧ r≤Tight.box (Breakpoint.extra W A) ∧ ∀ N' B, Valid W N' B →
      (r:Int)∣(N':Int)-(N:Int) → minimum (W.map B)≤minimum (W.map A) := by
  obtain ⟨r,p,s,c⟩:=transfer_witness h bound m large ((h.demand _).mpr (Nat.le_refl _))
  refine ⟨r,p,s,?_⟩
  intro N' B v e
  rw [h.minimum_eq,v.minimum_eq]
  exact Nat.add_le_add_left ((v.demand _).mp (c _ _ v e)) _

/-- Completely unconditional three-helper transfer. -/
theorem three (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset k M<N)
    (small : k≤3) (c : demand W A k) : demand W B k := by
  obtain ⟨q,qn,_,G,f,t,out⟩:=Sharper.Exact.general_program h bound m large c
  simpa only [ite_eq_left small,Nat.add_zero] using
    extension h v f t out qn (by omega)

/-- Four auxiliary gates at the source imply at most five at any valid
    destination. This theorem does not require even displacement. -/
theorem four_loss (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset 4 M<N)
    (c : demand W A 4) : demand W B 5 := by
  obtain ⟨q,qn,_,G,f,t,out⟩:=Sharper.Exact.general_program h bound m large c
  exact extension h v f t out qn (Nat.le_refl 4)

/-- No obstruction survives an even displacement. -/
theorem four (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset 4 M<N)
    (even : (2:Int)∣(N':Int)-(N:Int)) (c : demand W A 4) : demand W B 4 := by
  obtain ⟨q,n,_,G,f,len,outs⟩:=Sharper.Exact.general_program h bound m large c
  have out : ∀ p∈W,lifted p N (q*1)∈G:=by simpa using outs
  have disp : (N':Int)=(N:Int)+((N':Int)-N)*1 := by omega
  apply Classical.byContradiction;intro fail
  have u:=(obstruction h v f len out n disp fail).1
  have s:=spread_of_failure h v f len outs n even fail
  have r : Done q ((N':Int)-N) G G.length:=by
    simpa using finish (resolve n ((N':Int)-N)) n f u s .nil
  apply fail
  exact shrink (cost_done r n disp out v) (by omega)

/-- Optimal-cost transfer, with only the source required to be late. -/
theorem transfer_minimum (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset k M<N)
    (small : k≤4) (room : Breakpoint.extra W A≤k)
    (phase : k≤3 ∨ N%2=N'%2) : Breakpoint.extra W B ≤ Breakpoint.extra W A := by
  have late:=Nat.lt_of_le_of_lt (onset_mono room M) large
  have c:=(h.demand _).mpr (Nat.le_refl _)
  apply (v.demand _).mp
  by_cases easy:Breakpoint.extra W A≤3
  · exact three h v bound m late easy c
  have e:Breakpoint.extra W A=4:=by omega
  rw [e] at c late ⊢
  exact four h v bound m late (by omega) c

/-- Below the fourth auxiliary the truncated optimum is independent of N. -/
theorem clipped_three (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 3 M<N) (late : onset 3 M<N') :
    min (Breakpoint.extra W A) 4=min (Breakpoint.extra W B) 4 := by
  have x:=fun (a:Breakpoint.extra W A≤3)=>transfer_minimum h v bound m large (by decide) a (.inl (by decide))
  have y:=fun (a:Breakpoint.extra W B≤3)=>transfer_minimum v h bound m late (by decide) a (.inl (by decide))
  by_cases a:Breakpoint.extra W A≤3
  · have:=x a;have:=y (by omega);omega
  by_cases b:Breakpoint.extra W B≤3
  · have:=y b;omega
  omega

/-- Through four auxiliaries parity is sufficient, at all valid indices
    beyond a uniform bound. -/
theorem clipped_four (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 4 M<N) (late : onset 4 M<N') (phase : N%2=N'%2) :
    min (Breakpoint.extra W A) 5=min (Breakpoint.extra W B) 5 := by
  have x:=fun (a:Breakpoint.extra W A≤4)=>transfer_minimum h v bound m large (by decide) a (.inr phase)
  have y:=fun (a:Breakpoint.extra W B≤4)=>transfer_minimum v h bound m late (by decide) a (.inr phase.symm)
  by_cases a:Breakpoint.extra W A≤4
  · have:=x a;have:=y (by omega);omega
  by_cases b:Breakpoint.extra W B≤4
  · have:=y b;omega
  omega

/-- Any late crossing forces an exact 4/5 alternation of the *unclipped*
    optimum. Only the cheaper observation needs to be beyond the onset. -/
theorem exact_alternation (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 4 M<N) (low : Breakpoint.extra W A≤4) (high : 4<Breakpoint.extra W B) :
    Breakpoint.extra W A=4 ∧ Breakpoint.extra W B=5 ∧ N%2≠N'%2 ∧
    ∀ n C, Valid W n C → onset 4 M<n →
      Breakpoint.extra W C=if n%2=N%2 then 4 else 5 := by
  have phase : N%2≠N'%2:=by
    intro e
    have:=transfer_minimum h v bound m large (by decide) low (.inr e)
    omega
  have stable : ∀ {n C}, Valid W n C → onset 4 M<n → 4≤Breakpoint.extra W C := by
    intro n C valid big
    by_cases p:Breakpoint.extra W C≤3
    · have:=transfer_minimum valid v bound m
        (Nat.lt_of_le_of_lt (onset_mono (by decide : 3≤4) M) big)
        (by decide) p (.inl (by decide))
      omega
    omega
  have up : ∀ {n C}, Valid W n C → Breakpoint.extra W C≤5 :=
    fun valid=>(valid.demand _).mp (four_loss h valid bound m large ((h.demand _).mpr low))
  refine ⟨by have:=stable h large;omega,by have:=up v;omega,phase,?_⟩
  intro n C valid big
  have:=stable valid big
  have:=up valid
  split
  · rename_i e
    have:=transfer_minimum h valid bound m large (by decide) low (.inr e.symm)
    omega
  by_cases low':Breakpoint.extra W C≤4
  · have:=transfer_minimum valid v bound m big (by decide) low' (.inr (by omega))
    omega
  omega


theorem main_constants :
    factor 0=2 ∧ factor 1=5 ∧ factor 2=14 ∧ factor 3=54 ∧ factor 4=222 ∧
    onset 3 1=216 ∧ onset 3 2=270 ∧ onset 4 1=1110 ∧ onset 4 2=1332 := by decide

#print axioms main_constants
#print axioms optimum_periodic
#print axioms local_modulus
#print axioms transfer_minimum
#print axioms clipped_three
#print axioms clipped_four
#print axioms exact_alternation
end
end Breakpoint.Onset
