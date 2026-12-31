import FsExamples

/- An unrestricted bank cut can be returned to the full graph, with a
   prescribed target at its final gate. This lets a single obstruction
   control both phases through the mixed-component theorem. -/
namespace FiniteShift.Short
open Breakpoint RootThree Tiny
set_option Elab.async false
set_option maxRecDepth 4600
set_option maxHeartbeats 1200000

variable {W E G : Cells} {z w : Poly}

theorem back_in (sub : E⊆G) (h : z∈E++W) : z∈W++G :=
  List.mem_append.mpr ((List.mem_append.mp h).imp_left (fun t=>sub t)).symm

theorem full_chain (c : Chain E W) (live : ∀ x∈W,nonzero x)
    (run : Formal G) (cover : E⊆G) : Formal (W++G) := by
  induction c with
  | start => exact run
  | @push a b l m n _ ha hb p q ih =>
    exact .step (ih fun _ t => live _ (List.mem_cons_of_mem _ t))
      (back_in cover ha) (back_in cover hb) p q (fun _=>rfl) (live _ List.mem_cons_self)

/-- Stop at the selected occurrence. The actual output is a monomial
    list, so coefficientwise equality is sufficient even if its order,
    signs or multiplicities have changed in the expansion. -/
theorem stop_at (c : Chain E W) (live : ∀ x∈W,nonzero x) (run : Formal G)
    (cover : E⊆G) (mem : w∈W) (eq : Poly.Equal z w) :
    ∃ A, Formal (z::A) ∧ G⊆A ∧ A.length+1≤W.length+G.length := by
  induction c with
  | start => simp at mem
  | @push a b l m n prev ha hb p q ih =>
    have nz : ∀ x∈l,nonzero x:=fun _ t=>live _ (List.mem_cons_of_mem _ t)
    rcases List.mem_cons.mp mem with rfl|e
    · have yes : nonzero z := by
        obtain ⟨i,u⟩:=live _ List.mem_cons_self
        exact ⟨i,fun h=>u ((eq _).symm.trans h)⟩
      exact ⟨l++G,.step (full_chain prev nz run cover)
        (back_in cover ha) (back_in cover hb) p q eq yes,
        fun _ t=>List.mem_append_right _ t,by simp;omega⟩
    obtain ⟨A,ok,r,j⟩:=ih nz e
    exact ⟨A,ok,r,by simp;omega⟩

variable {N N' M D k L : Nat} {P : PolyZ} {T : List PolyZ} {A A' : PolyZ→Int}

def Prepared (T : List PolyZ) (N : Nat) :=
  ∀ q, ∃ G : Cells, Formal G ∧ G.length≤T.length+1 ∧ Printed N q (oneZ::T)⊆G

theorem unit_eval (N : Nat) : atN oneZ N=1 := by
  simp [oneZ,atN,evalPow,sigma,Rat.add_zero]

theorem free_env (h : Valid (P::T) N A)
    (b : ∀ p∈T,Height p M) (m : 1≤M) :
    Supplied (T.map A) (oneZ::T) N M := by
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact ⟨_,List.mem_cons_self,by simp [oneZ,Height];exact m,by simpa using unit_eval N⟩
  obtain ⟨p,r,rfl⟩:=List.mem_map.mp e
  exact ⟨_,List.mem_cons_of_mem _ r,b p r,h.value p (List.mem_cons_of_mem _ r)⟩

theorem not_given (h : Valid (P::T) N A) {q : Int}
    (w : Poly) (eq : Poly.Equal (lifted P N q) w) : w∉Printed N q (oneZ::T) := by
  intro m
  obtain ⟨p,r,rfl⟩:=List.mem_map.mp m
  have same : specialize 0 (lifted P N q)=specialize 0 (lifted p N q) := eq.testEq _
  have zero:(N:Int)=(N:Int)+0*q:=by simp
  rw [specialize_lifted _ zero,specialize_lifted _ zero,h.value P List.mem_cons_self] at same
  rcases List.mem_cons.mp r with rfl|s
  · rw [unit_eval,← Rat.intCast_one] at same
    have:=Rat.intCast_inj.mp same
    have:=h.positive P List.mem_cons_self
    omega
  rw [h.value p (List.mem_cons_of_mem _ s)] at same
  have d:=h.distinct
  rw [List.map_cons] at d
  exact (List.nodup_cons.mp d).1 (List.mem_map.mpr ⟨_,s,(Rat.intCast_inj.mp same).symm⟩)

theorem separate_paid (h : Valid (P::T) N A) (c : demand (P::T) A k) :
    ∃ l,FreeCut.Run (T.map A) l ∧ A P∈l ∧ l.length≤k+1 := by
  obtain ⟨l,run,out,len⟩:=c
  rw [List.map_cons] at out
  have a:=h.distinct
  rw [List.map_cons] at a
  obtain ⟨d,b⟩:=List.nodup_cons.mp a
  have g : (1::T.map A).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,b⟩
    intro t
    obtain ⟨p,r,e⟩:=List.mem_map.mp t
    have:=h.positive p (List.mem_cons_of_mem _ r)
    omega
  have e : ∀ x∈[A P],x∉1::T.map A := by
    intro x t
    obtain rfl:=List.mem_singleton.mp t
    have:=h.positive P List.mem_cons_self
    simp only [List.mem_cons]
    exact fun y=>y.elim (by omega) d
  obtain ⟨r,t,u⟩:=FreeCut.cut (E:=T.map A) (T:=[A P]) run out g e
  exact ⟨_,r,t List.mem_cons_self,by simp at len u;omega⟩

/-- The bank itself costs exactly one gate per non-unit supplied target.
    No gate order, intermediate label or shift is stipulated in the
    program to which the implication is applied. -/
theorem lift_bank (h : Valid (P::T) N A) (basis : Prepared T N)
    (b : ∀ p∈T,Height p M) (p : Height P D) (m : 1≤M)
    (mass : M*2^(k+1)+D<2^(L+1)) (small : k≤4) (wide : Wide (k+1) L N)
    (c : demand (P::T) A k) :
    ∃ q : Int,q≠0 ∧ ∃ G : Cells, Formal G ∧ G.length≤(P::T).length+k+1 ∧
        ∀ x∈P::T,lifted x N q∈G := by
  obtain ⟨l,r,a,u⟩:=separate_paid h c
  obtain ⟨q,n,_,_,W,C,len,v,w,mem,eq⟩:=
    live_cut r a (free_env h b m) p (h.value _ List.mem_cons_self) u (by omega) wide mass
  obtain ⟨G,f,s,t⟩:=basis q
  obtain ⟨X,y,j,k⟩:=stop_at C v f t ((List.mem_append.mp mem).resolve_left
      (not_given h w eq)) eq
  refine ⟨q,n,_,y,by simp only [List.length_cons];omega,?_⟩
  intro x mx
  rcases List.mem_cons.mp mx with rfl|mx
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (j (t (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ mx,rfl⟩)))

open Breakpoint.Project
theorem move_bank (h : Valid (P::T) N A) (h' : Valid (P::T) N' A') (basis : Prepared T N)
    (b : ∀ p∈T,Height p M) (p : Height P D) (m : 1≤M)
    (mass : M*2^(k+1)+D<2^(L+1)) (small : k≤4) (wide : Wide (k+1) L N)
    (c : demand (P::T) A k) (phase : k≤3 ∨ N%2=N'%2) :
    demand (P::T) A' k := by
  obtain ⟨q,n,G,f,len,outs⟩:=lift_bank h basis b p m mass small wide c
  by_cases few : k≤3
  · simpa only [ite_eq_left few,Nat.add_zero] using extension h h' f len outs n small
  have even : (2:Int)∣(N':Int)-(N:Int):=by omega
  have eq:k=4:=by omega
  subst k
  have out : ∀ p∈P::T,lifted p N (q*1)∈G:=by simpa using outs
  have disp : (N':Int)=(N:Int)+((N':Int)-N)*1 := by omega
  apply Classical.byContradiction;intro fail
  have u:=(obstruction h h' f len out n disp fail).1
  have s:=spread_of_failure h h' f len outs n even fail
  have r : Done q ((N':Int)-N) G G.length:=by
    simpa using finish (resolve n ((N':Int)-N)) n f u s .nil
  apply fail
  exact shrink (cost_done r n disp out h') (by omega)

#print axioms move_bank
end FiniteShift.Short
