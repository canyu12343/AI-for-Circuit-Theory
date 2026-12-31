import QfDichotomy

/- A computable universal budget for one fixed polynomial list.
   Consequently the untruncated optimum is eventually periodic. -/
namespace Breakpoint
open RootThree Project
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {W : List PolyZ} {N N' M k u j : Nat} {A B : PolyZ→Int}
variable {l m : List Rat} {w v : Rat}

def termMass (p : PolyZ) : Nat := (p.map (fun z=>z.1.natAbs)).sum
def easyCost (W : List PolyZ) := (W.map (fun p=>termMass p-1)).sum
def easyExtra (W : List PolyZ) := easyCost W - W.length

theorem merge_sum (r : Add l m ((u-1)+(j-1))) (x : Know m v) (y : Know m w)
    (a : u=0 → v=0) (b : j=0 → w=0) :
    ∃ p, Add l p (u+j-1) ∧ Know p (v+w) := by
  by_cases i:u=0
  · rw [a i,Rat.zero_add]
    exact ⟨_,r.weaken (by omega),y⟩
  by_cases t:j=0
  · rw [b t,Rat.add_zero]
    exact ⟨_,r.weaken (by omega),x⟩
  obtain ⟨_,h,z⟩:=Know.buy r.run x y
  exact ⟨_,(r.chain h).weaken (by omega),z⟩

theorem many_units (r : RationalRun l) (a : 1∈l) (n : Nat) :
    ∃ m,Add l m (n-1) ∧ Know m n := by
  induction n with
  | zero => exact ⟨_,.skip r _,by simpa using Know.zero l⟩
  | succ n ih =>
    obtain ⟨_,t,s⟩:=ih
    rw [Rat.natCast_add,show ((1:Nat):Rat)=1 by rfl]
    exact merge_sum (u:=n) (j:=1) (t.weaken (by omega)) s (Know.of_mem (t.sub a))
      (by intro u;simp [u]) (by omega)

theorem one_term (r : RationalRun l) (a : 1∈l) (c e : Int) :
    ∃ m, Add l m (c.natAbs-1) ∧ Know m ((c:Rat)*tw e) := by
  obtain ⟨_,t,s⟩:=many_units r a c.natAbs
  refine ⟨_,t,?_⟩
  rw [Rat.mul_comm]
  have k : SignedPower (tw e):=⟨e,.inl rfl⟩
  apply Know.scale _ k
  rcases Int.natAbs_eq c with h|h
  · exact s.of_class ⟨1,Dyadic.one,by rw [Rat.one_mul,← Rat.intCast_natCast];exact congrArg _ h⟩
  exact s.of_class ⟨-1,Dyadic.neg Dyadic.one,by
    have z:=congrArg (fun x:Int=>(x:Rat)) h
    simpa [Rat.intCast_neg,Rat.intCast_natCast,Rat.neg_mul,Rat.one_mul] using z⟩

theorem no_termMass (p : PolyZ) (h : termMass p=0) (N : Nat) : atN p N=0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [termMass,List.map_cons,List.sum_cons] at h
    have x:c.1=0:=by omega
    rw [atN,evalPow,sigma_cons]
    change (c.1:Rat)*tw ((N:Int)*c.2)+atN p N=0
    rw [x,ih (by unfold termMass;omega)]
    simp [Rat.zero_add]

theorem add_poly (r : RationalRun l) (a : 1∈l) (p : PolyZ) (N : Nat) :
    ∃ m, Add l m (termMass p-1) ∧ Know m (atN p N) := by
  induction p with
  | nil => exact ⟨_,.skip r _,Know.zero l⟩
  | cons z p ih =>
    obtain ⟨m,h,s⟩:=ih
    obtain ⟨t,k,w⟩:=one_term h.run (h.sub a) z.1 ((N:Int)*z.2)
    rw [atN,evalPow,sigma_cons]
    have b : termMass (z::p)=z.1.natAbs+termMass p:=by simp [termMass]
    rw [b]
    exact merge_sum ((h.chain k).weaken (by omega)) w (s.mono k.sub)
      (by intro c;have f:z.1=0:=(by omega);simp [f]) (fun c=>no_termMass _ c _)

end
end Breakpoint
