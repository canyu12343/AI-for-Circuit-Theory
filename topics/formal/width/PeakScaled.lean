import PeakPin
import SevenCert
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven Safe.Seven.Check Safe.Seven.Mesh

/- The final nine grids use X=M/128 in place of X=M/256.
   The decoded helper bound 256X=2M is still strictly below H. -/
structure View (g : Grid) (k : Nat) (M J H a B C d : Int) : Prop where
  big : 0<M
  mid : M≤J
  top : J<H
  oj : IsOdd J
  cap : 512*2^k≤H
  eqA : g.a.eval (2^(k+1))=a
  eqB : g.B.eval (2^(k+1))=B
  eqC : g.C.eval (2^(k+1))=C
  eqD : g.d.eval (2^(k+1))=d
  cover : ∀ x y, Small M x → Small M y → Gate x y J →
    ∃ p∈g.rows, Same (p.1.eval (2^(k+1))) (p.2.eval (2^(k+1))) x y
  gates : ∀ p∈g.rows, Gate (p.1.eval (2^(k+1))) (p.2.eval (2^(k+1))) J

variable {M J H a B C d : Int} {book i k : Nat} {g : Grid} {m : Marks} {z : Aff}

theorem fit_scaled (f : fits book i z) :
    decode book J k i=z.eval (2^(k+1)) := by
  simp only [fits,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at f
  obtain ⟨⟨⟨nz,v⟩,u⟩,e⟩ := f
  rw [decoded nz v]
  unfold atPower lin Aff.eval
  rw [←u,←e,Int.pow_succ]
  grind

theorem View.decoded_bound (inst : View g k M J H a B C d) (book i : Nat) :
    Small H (decode book J k i) := by
  have := inst.big
  have := inst.mid
  have := inst.top
  by_cases nz : i=0
  · subst i
    simp only [decode,beq_self_eq_true,ite_true]
    exact ⟨by omega,inst.top,inst.oj⟩
  by_cases e : valid (tag book i)
  · rw [decoded nz e]
    exact sm_increase _ (atPower_ok _ e) inst.cap
  simp [decode,nz,e]
  exact ⟨by decide,by omega,one_odd⟩

theorem View.rows (inst : View g k M J H a B C d) (ok : agrees book m g)
    {x y : Nat} (yes : inRows m x y) :
    Gate (decode book J k x) (decode book J k y) J := by
  simp only [agrees,Bool.and_eq_true] at ok
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp yes
  obtain ⟨q,hq,fit⟩ := (parallel_ok ok.2).1 _ hp
  simp only [mirrors,Bool.and_eq_true] at fit
  have gp : Gate (decode book J k p.1) (decode book J k p.2) J := by
    rw [fit_scaled fit.1,fit_scaled fit.2];exact inst.gates _ hq
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  rcases e with ⟨e,f⟩|⟨e,f⟩ <;> subst x <;> subst y
  · exact gp
  exact gp.swap

theorem View.table (inst : View g k M J H a B C d) (ok : agrees book m g) :
    Table m (decode book J k) M J H (legal book m) := by
  have v := ok
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨decode_one v.1.1.1.1.1,inst.decoded_bound book,?_,?_⟩
  · intro x y sx sy gate
    obtain ⟨q,hq,eq⟩ := inst.cover x y sx sy gate
    obtain ⟨p,hp,fit⟩ := (parallel_ok v.2).2 _ hq
    simp only [mirrors,Bool.and_eq_true] at fit
    exact ⟨p,hp,by rw [fit_scaled fit.1,fit_scaled fit.2];exact eq⟩
  intro token yes
  simp only [legal,beq_iff_eq] at yes
  split at yes
  next h =>
    rw [h]
    exact gate_pivot (inst.rows ok yes)
  split at yes
  next h =>
    rw [h]
    exact inst.rows ok yes
  exact small_sound yes J k

theorem View.handles (inst : View g k M J H a B C d)
    {p : Proof} (ok : verify g p) : Handles M J H a B C d := by
  simp only [verify,Bool.and_eq_true] at ok
  have h := plan_sound (inst.table ok.1) ok.2
  have fit := ok.1
  simp only [agrees,Bool.and_eq_true] at fit
  obtain ⟨⟨⟨⟨⟨_,fa⟩,fb⟩,fc⟩,fd⟩,_⟩ := fit
  rw [fit_scaled fa,fit_scaled fb,fit_scaled fc,fit_scaled fd,
    inst.eqA,inst.eqB,inst.eqC,inst.eqD] at h
  exact h

#print axioms View.handles
end Safe.Peak
