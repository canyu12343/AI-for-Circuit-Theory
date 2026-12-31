import FsQuarticBank

/- Exact quantifiers of the first unstable auxiliary budget. Each of
   the two individual finite exclusions suffices for sharpness. -/
namespace FiniteShift.Primary
open Breakpoint
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
variable {k M : Nat} {W : List PolyZ}

def Settles (W : List PolyZ) (k : Nat) :=
  ∃ b : Nat,∀ N A N' A', b<N → b<N' → Valid W N A → Valid W N' A' →
    (demand W A k ↔ demand W A' k)

def Universal (k : Nat) :=
  ∀ W : List PolyZ, ∀ M : Nat, 1≤M → (∀ p∈W,Height p M) → Settles W k

theorem earlier (small : k≤3) : Universal k := by
  intro W M m ht
  refine ⟨Tight.onset k M,?_⟩
  intro N A N' A' large late h v
  exact ⟨Tight.three h v ht m large small,Tight.three v h ht m late small⟩

theorem seven (odd : Seven.Seed) : ¬Settles Seven.family 4 := by
  rintro ⟨b,t⟩
  let m:=2*(b+801)
  have a:Seven.shortCutoff m<m:=by unfold Seven.shortCutoff m;split <;> omega
  have e:Seven.shortCutoff (m+1)<m+1:=by unfold Seven.shortCutoff m;split <;> omega
  have p:m%2=0:=by unfold m;omega
  have r:(m+1)%2≠0:=by omega
  have u:=t m _ (m+1) _ (by unfold m;omega) (by unfold m;omega)
    (Seven.valid (by unfold m;omega)) (Seven.valid (by unfold m;omega))
  rw [demand,demand,Seven.value,Seven.value,Seven.one_test odd a,
    Seven.one_test odd e,ite_eq_left p,ite_eq_right r,show Seven.family.length=7 by rfl] at u
  omega

theorem quartic (odd : Quartic.Seed) : ¬Settles Quartic.family 4 := by
  rintro ⟨b,t⟩
  let m:=2*(b+1441)
  have a:Quartic.shortCutoff m<m:=by unfold Quartic.shortCutoff m;split <;> omega
  have e:Quartic.shortCutoff (m+1)<m+1:=by unfold Quartic.shortCutoff m;split <;> omega
  have p:m%2=0:=by unfold m;omega
  have r:(m+1)%2≠0:=by omega
  have u:=t m _ (m+1) _ (by unfold m;omega) (by unfold m;omega)
    (Quartic.valid (by unfold m;omega)) (Quartic.valid (by unfold m;omega))
  rw [demand,demand,Quartic.value,Quartic.value,Quartic.one_test odd a,
    Quartic.one_test odd e,ite_eq_left p,ite_eq_right r,show Quartic.family.length=4 by rfl] at u
  omega

theorem first_break (finite : Seven.Seed ∨ Quartic.Seed) :
    (∀ j, j<4 → Universal j) ∧ ¬Universal 4 := by
  refine ⟨fun j h=>earlier (by omega),?_⟩
  intro u
  rcases finite with e|e
  · exact seven e (u _ 2 (by decide) Seven.height)
  exact quartic e (u _ 363 (by decide) (fun _ t=>((Quartic.all_rows 2).decode.2 _ t).1))

#print axioms earlier
#print axioms seven
#print axioms quartic
#print axioms first_break
end FiniteShift.Primary
