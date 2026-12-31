import FmRecovery

/-! Realize the positive high remainder. One permitted carry at the
top and at most one paid addition of unit inputs per ordinary digit. -/
namespace FanIn.Mixed
open FanIn.Tail

variable {g x y d r : Nat} {net : Graph}

theorem small_add (circuit : Circuit g net) (h : Ready net d x) (digit : y<g) :
    ∃ out n, n≤1 ∧ Extends g net out n ∧ Ready out (d+1) (x+y) := by
  by_cases empty : y=0
  · subst y
    exact ⟨net,0,Nat.zero_le _,.refl circuit,h.later (by omega)⟩
  let args := x :: List.replicate y 1
  have low : 2≤args.length := by simp only [args,List.length_cons,List.length_replicate]; omega
  have high : args.length≤g := by simp [args]; omega
  have old : ∀ z∈args, Ready net d z := by
    intro z hz
    rcases List.mem_cons.mp hz with eq|rest
    · rwa [eq]
    · exact Or.inl (List.mem_replicate.mp rest).2
  obtain ⟨out,e,gate⟩ := new_sum circuit _ low high old
  refine ⟨out,1,Nat.le_refl _,e,?_⟩
  simpa [args,List.sum_replicate_nat] using gate

theorem digits (hg : 2≤g) (circuit : Circuit g net) (start : Ready net d x)
    (bound : y<2*g^r) :
    ∃ out n, n≤2*r+1 ∧ Extends g net out n ∧
      Ready out (d+(2*r+1)) (g^r*x+y) := by
  induction r generalizing y with
  | zero =>
    have b : y<g := by simp at bound; omega
    simpa using small_add circuit start b
  | succ r ih =>
    have pos : 0<g := by omega
    have upper : y/g<2*g^r := by
      apply (Nat.div_lt_iff_lt_mul pos).2
      rw [Nat.mul_assoc,←Nat.pow_succ]
      exact bound
    obtain ⟨mid,m,mle,e,h⟩ := ih upper
    obtain ⟨post,f,all⟩ := full_steps hg e.legal h 1
    have z := all 1 (by omega)
    rw [Nat.pow_one] at z
    obtain ⟨out,n,nle,t,done⟩ := small_add f.legal z (Nat.mod_lt y pos)
    have same : g*(g^r*x+y/g)+y%g=g^(r+1)*x+y := by
      rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod,Nat.pow_succ,
        Nat.mul_assoc]
      ac_rfl
    rw [same,show d+(2*r+1)+1+1=d+(2*(r+1)+1) by omega] at done
    exact ⟨out,m+1+n,by omega,(e.thenDo f).thenDo t,done⟩

end FanIn.Mixed
