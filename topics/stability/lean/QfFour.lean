import QfTerminal

/- End-to-end transfer from an unrestricted integer program. The
   hypotheses have no formal circuit, grade count or shape premise. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

variable {W : List PolyZ} {N N' M : Nat} {A B : PolyZ→Int} {c : Int}


theorem cost_done (r : Done q d G k)
    (n : q≠0) (h : (N':Int)=(N:Int)+d*u)
    (outs : ∀ p∈W,lifted p N (q*u)∈G) (v : Valid W N' B) :
    FreeCut.Cost (W.map B) (k-1) := by
  obtain ⟨l,run,len,cov⟩:=r
  have lifts : ∀ t∈W.map B, ∃ x∈l, DyadicEq (t:Rat) x := by
    intro t h0
    obtain ⟨p,t0,rfl⟩:=List.mem_map.mp h0
    have s:=cov _ (outs p t0) (simple_lift _ _ _ _) 0
    rw [eval_lift _ n h,v.value _ t0] at s
    apply Or.resolve_left s
    rw [Rat.intCast_eq_zero_iff]
    have:=v.positive p t0;omega
  obtain ⟨x,w,g,j⟩:=run.toCostFromScale v.good lifts
  exact ⟨x,w,g,by omega⟩


/-- No obstruction survives an even displacement. -/
theorem four (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset 4 M<N)
    (even : (2:Int)∣(N':Int)-(N:Int)) (c : demand W A 4) : demand W B 4 := by
  obtain ⟨q,n,_,G,f,len,outs⟩:=h.program bound m large c
  have out : ∀ p∈W,lifted p N (q*1)∈G:=by simpa using outs
  have disp : (N':Int)=(N:Int)+((N':Int)-N)*1 := by omega
  apply Classical.byContradiction;intro fail
  have u:=(obstruction h v f len out n disp fail).1
  have s:=spread_of_failure h v f len outs n even fail
  have r : Done q ((N':Int)-N) G G.length:=by
    simpa using finish (resolve n ((N':Int)-N)) n f u s .nil
  apply fail
  exact shrink (cost_done r n disp out v) (by omega)

/-- Eventual parity stability of the feasible set at four auxiliaries. -/
theorem parity (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset 4 M<N) (late : onset 4 M<N')
    (even : (2:Int)∣(N':Int)-(N:Int)) :
    demand W A 4 ↔ demand W B 4 := by
  have rev:(2:Int)∣(N:Int)-(N':Int):=by
    rw [←Int.neg_sub];exact Int.dvd_neg.mpr even
  exact ⟨four h v bound m large even, four v h bound m late rev⟩

#print axioms four
#print axioms parity
end
end Breakpoint.Project
