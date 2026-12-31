import GcHere
namespace Fixed.Tri
open Low Ratios
open Probes (Block)
variable {m i j : Nat} {N : Net}

def supply (P : Block) (v : Int) := P.right=v ∨ P.last=v

theorem exists_test (g : N.Run Gate m) (ok : N.Has m) (hj : j<2*m) :
    ∃ i<2*m, supply (N.test i) (T m j) := by
  have c := first g ok
  have q {v} (f : Few v 2) (e : T m j=v) : False :=
    notShort (ask_sp hj).far (a:=2) (by simp [ask]) e (f.short (Nat.le_refl _))
  rcases ok.2.2 _ hj with a|a|⟨i,hi,e⟩|⟨t,ht,e⟩|⟨i,hi,f⟩|⟨i,hi,f⟩
  · exact (notShort (ask_sp hj).far (a:=1) (by simp [ask]) a (Few.one.short (Nat.le_refl _))).elim
  · exact (shortR g c.names hj a).elim
  · exact (q (un (g.source _ hi)) e).elim
  · exact (c.all _ ht _ hj e).elim
  · rcases f with e|e|e|e
    · exact (q (un (g.newY _ hi)) e).elim
    · exact (q (un (g.newX _ hi)) e).elim
    · exact (shortL g ok c.names hi hj e).elim
    exact (shortZ g ok hi hj e).elim
  refine ⟨i,hi,?_⟩
  rcases f with e|e|e
  · let W : Part (ask m j) (N.test i).left 4 := Part.whole (ask_sp hj).far e rfl
    exact (rejectTwins W (g.edge hi).1 (un (g.single hi)) (ask_unique hj)).elim
  · exact .inl e.symm
  exact .inr e.symm
end Fixed.Tri
