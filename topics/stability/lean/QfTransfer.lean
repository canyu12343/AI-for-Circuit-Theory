import QfCharge

/- Back to the original circuit problem. In particular a change with
   four helpers can cost at most one additional gate. -/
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


theorem eval_lift (p : PolyZ) (n : q≠0) (h : (N':Int)=(N:Int)+d*u) :
    comp q d (lifted p N (q*u)) 0=atN p N' := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [comp,lifted,packet,List.map_cons,Poly.test,Mon.test,atN,evalPow,sigma_cons] at *
    rw [ih,h,Int.add_mul,Int.mul_assoc d,tw_add,Rat.mul_assoc]
    simp only [weight,Int.mul_assoc q,Int.mul_emod_right,Int.zero_emod,↓reduceIte,
      Int.sub_zero,Int.mul_ediv_cancel_left _ n]

theorem simple_lift (q u : Int) (p : PolyZ) (N : Nat) :
    Simple q (lifted p N (q*u)) := by
  apply Simple.of_center (i:=0)
  intro i w
  obtain ⟨m,h,rfl⟩:=List.mem_map.mp (coeff_witness w)
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
  simp only [Int.mul_assoc q,Int.mul_emod_right,Int.zero_emod]

def singles (q : Int) (G : Cells) := G.filter (fun x=>decide (Simple q x))

theorem mem_singles : x∈singles q G ↔ x∈G ∧ Simple q x := by simp [singles]

theorem partition (q : Int) (G : Cells) :
    mixed q G + (singles q G).length=G.length := by
  induction G with
  | nil => rfl
  | cons z G ih =>
    rw [mixed_cons]
    unfold singles at *
    by_cases e:Simple q z <;> simp [e] <;> omega

theorem has_base (f : Formal G) : [1]∈G := by
  induction f with
  | base => exact List.mem_cons_self
  | step _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem count_lift (h : Valid W N A) (n : q≠0)
    (f : Formal G) (outs : ∀ p∈W,lifted p N (q*u)∈G) :
    W.length+1+mixed q G≤G.length := by
  have dist : (1::W.map A).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,h.distinct⟩
    intro w
    obtain ⟨p,e,j⟩:=List.mem_map.mp w
    have:=h.positive p e;omega
  have unique : ((1::W.map A).map (fun j:Int=>(j:Rat))).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun w t=>w (Rat.intCast_inj.mp t)) dist)
  have sub : ((1::W.map A).map (fun j:Int=>(j:Rat))) ⊆
      (singles q G).map (fun x=>comp q 0 x 0) := by
    intro v t
    obtain ⟨j,s,rfl⟩:=List.mem_map.mp t
    rcases List.mem_cons.mp s with rfl|s
    · exact List.mem_map.mpr ⟨_,mem_singles.mpr ⟨has_base f,base_simple _⟩,
        by simp [base_one]⟩
    obtain ⟨p,m,rfl⟩:=List.mem_map.mp s
    refine List.mem_map.mpr ⟨_,mem_singles.mpr ⟨outs _ m,simple_lift _ _ _ _⟩,?_⟩
    exact (eval_lift p n (N':=N) (by simp)).trans (h.value _ m)
  have t:=unique.length_le_of_subset sub
  simp only [List.length_map,List.length_cons] at t
  have :=partition q G
  omega

theorem cost_ready (r : Ready q d G k)
    (n : q≠0) (h : (N':Int)=(N:Int)+d*u)
    (outs : ∀ p∈W,lifted p N (q*u)∈G) (v : Valid W N' B) :
    FreeCut.Cost (W.map B) (k-1) := by
  obtain ⟨l,run,len,cov⟩:=r.outputs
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

theorem shrink {f1 : Nat} (a : FreeCut.Cost (W.map A) k)
    (b : k≤f1) : FreeCut.Cost (W.map A) f1 := by
  obtain ⟨x,g,o,m⟩:=a
  exact ⟨x,g,o,Nat.le_trans m b⟩

theorem coarse (h : Valid W N A) (v : Valid W N' B)
    (f : Formal G) (len : G.length≤W.length+k+1)
    (outs : ∀ p∈W,lifted p N (q*u)∈G)
    (n : q≠0) (disp : (N':Int)=(N:Int)+d*u) (lim : k≤4) :
    demand W B (k + if mixed q G≤3 then 0 else 1) := by
  have bound :=count_lift h n f outs
  have r:=project f n d (by omega)
  apply shrink (cost_ready r n disp outs v)
  omega

theorem extension (h : Valid W N A) (v : Valid W N' B)
    (f : Formal G) (len : G.length≤W.length+k+1)
    (outs : ∀ p∈W,lifted p N q∈G) (n : q≠0) (lim : k≤4) :
    demand W B (k + if k≤3 then 0 else 1) := by
  have out : ∀ p∈W,lifted p N (q*1)∈G:=by simpa using outs
  have bound:=count_lift h n f out
  have disp : (N':Int)=(N:Int)+((N':Int)-N)*1 := by omega
  apply shrink (coarse h v f len out n disp lim)
  split <;> split <;> omega

/-- Completely unconditional three-helper transfer. -/
theorem three (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset k M<N)
    (small : k≤3) (c : demand W A k) : demand W B k := by
  obtain ⟨q,qn,_,G,f,t,out⟩:=h.program bound m large c
  simpa only [ite_eq_left small,Nat.add_zero] using
    extension h v f t out qn (by omega)

/-- Four auxiliary gates at the source imply at most five at any valid
    destination. This theorem does not require even displacement. -/
theorem four_loss (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset 4 M<N)
    (c : demand W A 4) : demand W B 5 := by
  obtain ⟨q,qn,_,G,f,t,out⟩:=h.program bound m large c
  exact extension h v f t out qn (Nat.le_refl 4)

theorem stable (h : Valid W N A) (v : Valid W N' B)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset k M<N) (late : onset k M<N') (small : k≤3) :
    demand W A k ↔ demand W B k :=
  ⟨three h v bound m large small,three v h bound m late small⟩

/-- Failure to transfer uses all four helper positions under any
    admissible coarsening of the grading. -/
theorem obstruction (h : Valid W N A) (v : Valid W N' B)
    (f : Formal G) (len : G.length≤W.length+4+1)
    (outs : ∀ p∈W,lifted p N (q*u)∈G)
    (n : q≠0) (disp : (N':Int)=(N:Int)+d*u)
    (fail : ¬demand W B 4) :
    mixed q G=4 ∧ G.length=W.length+4+1 ∧ ¬Ready q d G G.length := by
  have bound:=count_lift h n f outs
  have missed : ¬Ready q d G G.length := by
    intro r;apply fail;apply shrink (cost_ready r n disp outs v);omega
  have up: 3<mixed q G := by
    apply Nat.lt_of_not_ge
    intro le
    apply missed
    simpa only [ite_eq_left le,Nat.add_zero] using project f n d (by omega)
  exact ⟨by omega,by omega,missed⟩

#print axioms three
#print axioms four_loss
#print axioms stable
#print axioms obstruction
end
end Breakpoint.Project
