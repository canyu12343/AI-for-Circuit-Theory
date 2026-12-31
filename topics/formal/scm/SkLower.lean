import SkCharge
import SkUnfold

namespace Single.Board

/-- No bound on either shifts or internal magnitudes is used. -/
theorem cover_of_circuit {B : Board} (sep : B.Separates)
    {t : List Nat} {D n : Nat}
    (ht : t.Pairwise (fun i j => i+2≤j ∨ j+2≤i))
    (len : t.length = 2^D) (ok : ∀ x ∈ t, B.valid x)
    (c : Circuit n) {o : Nat} (out : o ≤ n)
    (depth : c.level o ≤ D) (eq : c.value o = ds t) :
    c.level o = D ∧ ∃ vs, B.Covers t vs ∧ t.length + vs.length ≤ 1 + B.count t + n := by
  obtain ⟨tight,q,p,_,co⟩ := unfold_of_tight ht len c out depth eq
  have uniq : t.Nodup := ht.imp (by intro a b h; omega)
  have g : B.Good q.leaves :=
    ⟨p.symm.nodup_iff.mp uniq,fun x h => ok x (p.subset h)⟩
  obtain ⟨vs,hv,b⟩ := extract sep g co
  have eqc : B.count q.leaves = B.count t := (p.filter B.anchor).length_eq
  rw [eqc, p.length_eq] at b
  exact ⟨tight,vs,fun x h => hv _ (p.symm.subset h),b⟩

theorem lower {B : Board} (sep : B.Separates)
    {t : List Nat} {D n τ : Nat}
    (ht : t.Pairwise (fun i j => i+2≤j ∨ j+2≤i))
    (len : t.length = 2^D) (ok : ∀ x ∈ t, B.valid x)
    (minim : ∀ vs, B.Covers t vs → τ ≤ vs.length)
    (c : Circuit n) {o : Nat} (out : o ≤ n)
    (depth : c.level o ≤ D) (eq : c.value o = ds t) :
    t.length + τ ≤ 1 + B.count t + n := by
  obtain ⟨_,vs,hv,b⟩ := cover_of_circuit sep ht len ok c out depth eq
  exact Nat.le_trans (Nat.add_le_add_left (minim vs hv) _) b

#print axioms cover_of_circuit
#print axioms lower
end Single.Board
