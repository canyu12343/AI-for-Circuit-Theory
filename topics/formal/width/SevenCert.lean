import SevenGate
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {M J H X : Int} {w k l r s t i book : Nat} {g : Mesh.Grid}
  {m : Marks} {z : Mesh.Aff} {a B C d : Int}

structure Proof where
  book : Nat
  m : Marks
  plan : Plan
  deriving Repr

def verify (g : Mesh.Grid) (p : Proof) :=
  agrees p.book p.m g && testPlan p.m (legal p.book p.m) p.plan

theorem verify_sound (inst : Mesh.Instance g w M J H a B C d)
    {p : Proof} (ok : verify g p) : Handles M J H a B C d := by
  simp only [verify,Bool.and_eq_true] at ok
  have h := plan_sound (toTable inst ok.1) ok.2
  have fit := ok.1
  simp only [agrees,Bool.and_eq_true] at fit
  obtain ⟨⟨⟨⟨⟨_,fa⟩,fb⟩,fc⟩,fd⟩,_⟩ := fit
  rw [decode_fit inst.hw fa,decode_fit inst.hw fb,decode_fit inst.hw fc,decode_fit inst.hw fd,
    inst.eqA,inst.eqB,inst.eqC,inst.eqD] at h
  exact h

def Working (gs : List Mesh.Grid) := ∀ g∈gs, ∃ p, verify g p

theorem confirmed (gs : List Mesh.Grid) (ps : List Proof) (ok : zipped verify gs ps) :
    Working gs := zipped_ok ok

theorem join {gs : List Mesh.Grid} (n : Nat)
    (l : Working (gs.take n)) (r : Working (gs.drop n)) : Working gs := by
  intro g hg
  have all : g∈gs.take n ++ gs.drop n := by rw [List.take_append_drop];exact hg
  exact (List.mem_append.mp all).elim (l g) (r g)

def Accepted (count : Nat) (grids : Nat → List Mesh.Grid) :=
  ∀ idx, idx<count → Working (grids idx)

theorem reduce (count : Nat) (grids : Nat → List Mesh.Grid)
    (whole : Mesh.Universe count grids) (verified : Accepted count grids) : Classification := by
  apply reduction
  intro w p r s u h i τ M J H a B C d b c η f g q fr hh
  obtain ⟨idx,less,z,hz,inst⟩ := whole fr hh
  obtain ⟨proof,yes⟩ := verified idx less z hz
  exact verify_sound inst yes

#print axioms verify_sound
#print axioms reduce
end Safe.Seven.Check
