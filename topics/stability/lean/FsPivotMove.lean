import FsPivot

/- Improvement of the sufficient threshold for a one-output program
   with a symbolically constructible bank. -/
namespace FiniteShift.Pivot
open Breakpoint RootThree Tiny Short
set_option Elab.async false
set_option maxRecDepth 4600
set_option maxHeartbeats 1500000
variable {r : List Nat} {N N' k M D L : Nat} {u v : Vec Nat} {w : Row}
    {q z : Int} {B l : V} {Z : List PolyZ} {goal : PolyZ}

theorem pivot_equation (nd : r.Nodup) (len : r.length≤k)
    (thin : Thin r N L u) (large : Pivot.Room k L N) (binary : Light w)
    (light : ∀ i,Tight.window L w Slot.a (index r N 0 u) i < 2^(L+1))
    (zero : val r N u w=0) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤Tight.box k ∧ ∃ v, Poly.Equal (liftedRow r N u q v w) [] := by
  obtain ⟨q,n,h,v,p⟩:=pivot_rates nd len thin large
  refine ⟨q,n,h,v,?_⟩
  have same : ∀ x∈w,∀ y∈w,(index r N 0 u x-index r N 0 u y).natAbs≤L →
      index r q 0 v x=index r q 0 v y := by
    intro x hx y hy a
    have sm : ∀ j∈r,(x.d j - y.d j).natAbs≤1 := by
      intro j _
      have e:=(binary _ hx).2 j
      have f:=(binary _ hy).2 j
      omega
    rw [←idx_sub,affine,Int.mul_zero,Int.add_zero] at a
    apply Int.sub_eq_zero.mp
    rw [←idx_sub,affine,Int.mul_zero,Int.add_zero]
    exact p (fun j=>x.d j-y.d j) (x.c-y.c) sm a
  intro i
  rw [liftedRow,packet_coeff]
  exact Tight.dyadic_split light same zero i

theorem pivot_one (nd : r.Nodup) (len : r.length≤k) (thin : Thin r N L u)
    (large : Pivot.Room k L N) (mass : M+D<2^(L+1))
    (hw : Tight.Paths r N L u w k M) (hz : Height goal D)
    (eq : val r N u w=atN goal N) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤Tight.box k ∧ ∃ v,
      Poly.Equal (lifted goal N q) (liftedRow r N u q v w) := by
  let t:=neutral goal
  let a:=w++bumpRow t minus none
  have p : ShiftAt r none := by intro n e;cases e
  have ht : Tight.Paths r N L u t k D := Tight.neutral_paths r u k hz large.1
  have bits : Light a := by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact ⟨(hw.raw.1 _ m).1,(hw.raw.1 _ m).2.1⟩
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
    obtain ⟨e,b,_⟩:=ht.raw.1 _ hy
    simp [bump,e,minus,b]
  have light : ∀ i,Tight.window L a Slot.a (index r N 0 u) i < 2^(L+1) := by
    intro i
    rw [show a=w++bumpRow t minus none by rfl,Tight.window_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (hw.localCap _) (ht.charge _ p nd 0 _)) mass
  have zero : val r N u a=0 := by
    change evalPow (w++bumpRow t minus none) _ _=0
    rw [evalPow_append,ht.raw.shift_eval _ p nd]
    change val r N u w+minus.rat 0*val r N u t=0
    rw [eq,show minus.rat 0= -1 by simp [minus,Mult.rat],show t=neutral goal by rfl,neutral_val]
    grind only
  obtain ⟨q,n,b,v,e⟩:=pivot_equation nd len thin large bits light zero
  refine ⟨q,n,b,v,?_⟩
  unfold a liftedRow at e
  rw [packet_append,ht.raw.shift_poly _ p nd,show t=neutral goal by rfl,neutral_lift] at e
  exact cancel_rhs [] _ _ 0 0 e



theorem pivot_cut {P : Int → PolyZ}
    (model : Table P (z::B) N (max M D)) (oddB : ∀ x∈B,Gap.IsOdd x)
    (pos : 0<L) (m : 1≤M) (cost : max M D+max M D<2^(L+1))
    (s : FreeCut.Run B l) (out : z∈l) (env : Supplied B Z N M)
    (hz : Height goal D) (eq : atN goal N=(z:Rat))
    (len : l.length≤k) (large : Pivot.Room k L N) (mass : M*2^k+D<2^(L+1)) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤Tight.box k ∧ ∃ W, Chain (Printed N q Z) W ∧
      W.length≤k ∧ (∀ p∈W,nonzero p) ∧ ∃ w∈Printed N q Z++W, Poly.Equal (lifted goal N q) w := by
  obtain ⟨u,p⟩:=schedule s
  have thin:=forced model (by omega) large.1 pos cost oddB s p out len
  obtain ⟨W,lw,c,zp,a⟩:=Short.build p env large.1 (paid_nz s) (r:=List.range k) List.nodup_range
    (by simpa using len) rfl
  obtain ⟨w,b,e,mem⟩:=a z (.inr out)
  have bound:=b.mono len (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) len))
  obtain ⟨q,n,h,v,y⟩:=pivot_one List.nodup_range (Nat.le_of_eq List.length_range) thin
    large mass bound hz (e.trans eq.symm)
  exact ⟨q,n,h,_,c _ v,by simpa [lw] using len,zp _ _,_,mem _ _,y⟩

variable {P : PolyZ} {T : List PolyZ} {A A' : PolyZ→Int}

theorem lift_with_pivot (h : Valid (P::T) N A) (basis : Prepared T N)
    (b : ∀ p∈T,Height p M) (p : Height P D) (m : 1≤M)
    (mass : M*2^(k+1)+D<2^(L+1)) (pos : 0<L) (cost : max M D+max M D<2^(L+1))
    (wide : Pivot.Room (k+1) L N) (c : demand (P::T) A k) :
    ∃ q : Int,q≠0 ∧ ∃ G : Cells, Formal G ∧ G.length≤(P::T).length+k+1 ∧
        ∀ x∈P::T,lifted x N q∈G := by
  have high : ∀ x∈P::T, Height x (max M D) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|e
    · exact ⟨p.1,fun y hy=>Nat.le_trans (p.2 y hy) (Nat.le_max_right _ _)⟩
    exact ⟨(b _ e).1,fun y hy=>Nat.le_trans ((b _ e).2 y hy) (Nat.le_max_left _ _)⟩
  obtain ⟨X,model,_⟩:=h.lookup high
  rw [List.map_cons] at model
  have oddB : ∀ x∈T.map A, Gap.IsOdd x :=
    fun x t=>(h.good x (List.mem_cons_of_mem _ t)).2
  obtain ⟨l,r,a,u⟩:=separate_paid h c
  obtain ⟨q,n,_,W,C,len,v,w,mem,eq⟩:=pivot_cut model oddB pos m cost r a (free_env h b m) p
    (h.value _ List.mem_cons_self) u wide mass
  obtain ⟨G,f,s,t⟩:=basis q
  obtain ⟨X,y,j,k⟩:=stop_at C v f t ((List.mem_append.mp mem).resolve_left
      (not_given h w eq)) eq
  refine ⟨q,n,_,y,by simp only [List.length_cons];omega,?_⟩
  intro x mx
  rcases List.mem_cons.mp mx with rfl|mx
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (j (t (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ mx,rfl⟩)))

open Breakpoint.Project
theorem pivot_transfer (h : Valid (P::T) N A) (h' : Valid (P::T) N' A') (basis : Prepared T N)
    (b : ∀ p∈T,Height p M) (p : Height P D) (m : 1≤M)
    (mass : M*2^(k+1)+D<2^(L+1)) (pos : 0<L) (cost : max M D+max M D<2^(L+1))
    (small : k≤4) (wide : Pivot.Room (k+1) L N)
    (c : demand (P::T) A k) (phase : k≤3 ∨ N%2=N'%2) :
    demand (P::T) A' k := by
  obtain ⟨q,n,G,f,len,outs⟩:=lift_with_pivot h basis b p m mass pos cost wide c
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

#print axioms pivot_cut
#print axioms pivot_transfer
end FiniteShift.Pivot
