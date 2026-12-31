import FsTinyMinor
import FsReduction

/- One target from an arbitrary free bank. Work with one shift per
   symmetric Gate. This includes the final gate. All masks are binary
   before taking differences, so no private column is eliminated. -/
namespace FiniteShift.Tiny
open Breakpoint RootThree
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

variable {r : List Nat} {N M D L k : Nat} {u v : Vec Nat} {w : Row}
    {q z : Int} {B l : V} {Z : List PolyZ} {goal : PolyZ}

def Light (w : Row) : Prop := ∀ x∈w,x.e=0 ∧ ∀ i, 0≤x.d i ∧ x.d i≤1

abbrev Neighbors (r : List Nat) (N L : Nat) (u : Vec Nat) (w : Row) :=
  {p : Slot Nat × Slot Nat // p.1∈w ∧ p.2∈w ∧
    (index r N 0 u p.1 - index r N 0 u p.2).natAbs≤L}

theorem one_equation (nd : r.Nodup) (len : r.length≤k) (hk : k≤5)
    (large : Room k L N) (binary : Light w)
    (light : ∀ i,energy w Slot.a (index r N 0 u) i ≤ 2^L)
    (zero : val r N u w=0) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ ∃ v, Poly.Equal (liftedRow r N u q v w) [] := by
  let d:=fun (j : Nat) (p : Neighbors r N L u w) => p.val.1.d j-p.val.2.d j
  let c:=fun (p : Neighbors r N L u w) => p.val.1.c-p.val.2.c
  let b:=fun (p : Neighbors r N L u w) =>
    index r N 0 u p.val.1-index r N 0 u p.val.2
  have small : ∀ x∈r.map d,∀ i,(x i).natAbs≤1 := by
    intro x m i
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp m
    have a:=(binary _ i.property.1).2 j
    have e:=(binary _ i.property.2.1).2 j
    unfold d
    omega
  have sol : Span (r.map d) (fun i=>(N:Int)*c i-b i) := by
    have e : (fun i=>(N:Int)*c i-b i)=
        (fun i=>(-1)*dot r (fun j=>d j i) u) := by
      funext i
      unfold d c b
      rw [←idx_sub]
      unfold affine
      grind
    rw [e]
    exact .mul _ (span_dot ..)
  obtain ⟨q,n,h,safe,s⟩:=unit_slope _ b c k N L (by simpa using len) hk small
    (fun i=>i.property.2.2) large sol
  obtain ⟨v,eq⟩:=s.extract nd
  let t:=fun j=>(-1)*v j
  refine ⟨q,n,h,safe,t,?_⟩
  have same : ∀ x∈w,∀ y∈w,(index r N 0 u x-index r N 0 u y).natAbs≤L →
      index r q 0 t x=index r q 0 t y := by
    intro x hx y hy a
    have e:=eq ⟨(x,y),hx,hy,a⟩
    dsimp only [d,c] at e
    apply Int.sub_eq_zero.mp
    rw [←idx_sub]
    unfold affine t
    rw [dot_mul,e]
    grind
  intro i
  rw [liftedRow,packet_coeff]
  exact dyadic_split light same zero i

theorem lift_one (nd : r.Nodup) (len : r.length≤k) (hk : k≤5)
    (large : Room k L N) (mass : M+D≤2^L)
    (hw : BoundRow r N u w k M) (hz : Height goal D)
    (eq : val r N u w=atN goal N) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ ∃ v,
      Poly.Equal (lifted goal N q) (liftedRow r N u q v w) := by
  let t:=neutral goal
  let a:=w++bumpRow t minus none
  have p : ShiftAt r none := by intro n e;cases e
  have ht : BoundRow r N u t k D := neutral_bound r u k hz large.1
  have bits : Light a := by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact ⟨(hw.1 _ m).1,(hw.1 _ m).2.1⟩
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
    obtain ⟨e,b,_⟩:=ht.1 _ hy
    simp [bump,e,minus,b]
  have light : ∀ i,energy a Slot.a (index r N 0 u) i ≤ 2^L := by
    intro i
    rw [show a=w++bumpRow t minus none by rfl,energy_append]
    exact Nat.le_trans (Nat.add_le_add (hw.2 _) (ht.shift_energy _ p nd 0 _)) mass
  have zero : val r N u a=0 := by
    change evalPow (w++bumpRow t minus none) _ _=0
    rw [evalPow_append,ht.shift_eval _ p nd]
    change val r N u w+minus.rat 0*val r N u t=0
    rw [eq,show minus.rat 0= -1 by simp [minus,Mult.rat],show t=neutral goal by rfl,neutral_val]
    grind only
  obtain ⟨q,n,b,safe,v,e⟩:=one_equation nd len hk large bits light zero
  refine ⟨q,n,b,safe,v,?_⟩
  unfold a liftedRow at e
  rw [packet_append,ht.shift_poly _ p nd,show t=neutral goal by rfl,neutral_lift] at e
  exact cancel_rhs [] _ _ 0 0 e


/-- An unrestricted integer run with one actual multiplier exponent
    recorded per paid gate, starting at the free bank. -/
inductive Schedule (B : V) (u : Vec Nat) : V → Prop
  | base : Schedule B u []
  | push {a b x : Int} {l : V} (prev : Schedule B u l)
      (ha : a∈1::B ∨ a∈l) (hb : b∈1::B ∨ b∈l)
      (gate : StepAt a b x (u l.length)) : Schedule B u (x::l)

theorem Schedule.prefix (s : Schedule B u l) (eq : ∀ i,i<l.length→u i=v i) :
    Schedule B v l := by
  induction s with
  | base => exact .base
  | @push a b x l prev ha hb gate ih =>
    rw [eq _ (by simp)] at gate
    exact .push (ih fun i h=>eq _ (by simp;omega)) ha hb gate

theorem schedule (s : FreeCut.Run B l) : ∃ u, Schedule B u l := by
  induction s with
  | start => exact ⟨fun _=>0,.base⟩
  | @step a b x l prev ha hb g _ _ ih =>
    obtain ⟨u,p⟩:=ih
    obtain ⟨z,e⟩:=step_shift g
    let v := fun i=>if i=l.length then z else u i
    refine ⟨v,.push (p.prefix fun i h=>by simp [v,show i≠l.length by omega]) ha hb ?_⟩
    simpa [v] using e

/-- Only the final equality is imposed. The internal formal labels
    are the uncombined monomials obtained by following the wires. -/
inductive Chain (E : Cells) : Cells → Prop
  | start : Chain E []
  | push {a b : Poly} {l : Cells} {m n : Mon} (prev : Chain E l)
      (ha : a∈E++l) (hb : b∈E++l) (hm : SignedPower m.r) (hn : SignedPower n.r) :
      Chain E ((scaleP m a ++ scaleP n b)::l)

def Printed (N : Nat) (q : Int) (Z : List PolyZ) : Cells := Z.map (fun z=>lifted z N q)

def Layout (r : List Nat) (N : Nat) (u : Vec Nat) (M : Nat) (B l : V)
    (Z : List PolyZ) (W : List Row) : Prop :=
  W.length=l.length ∧
  (∀ q v, Chain (Printed N q Z) (W.map (liftedRow r N u q v))) ∧
  ∀ x,x∈1::B ∨ x∈l → ∃ w : Row, BoundRow r N u w l.length (M*2^l.length) ∧
    val r N u w=(x:Rat) ∧
    ∀ q v, liftedRow r N u q v w ∈ Printed N q Z ++ W.map (liftedRow r N u q v)

def Supplied (B : V) (Z : List PolyZ) (N M : Nat) :=
  ∀ x∈1::B, ∃ p∈Z, Height p M ∧ atN p N=(x:Rat)

theorem supplied (ok : Rows N M B Z) (h : 1≤M) : Supplied B (oneZ::Z) N M := by
  have p : ∀ x∈B, ∃ z∈Z, Height z M ∧ atN z N=(x:Rat) := by
    clear h
    induction ok with
    | nil => simp
    | cons b v tail ih =>
      intro x m
      rcases List.mem_cons.mp m with rfl|e
      · exact ⟨_,List.mem_cons_self,b,v⟩
      obtain ⟨z,m,w,t⟩:=ih _ e
      exact ⟨z,List.mem_cons_of_mem _ m,w,t⟩
  intro x m
  rcases List.mem_cons.mp m with rfl|e
  · exact ⟨_,List.mem_cons_self,by simp [oneZ,Height];exact h,
      by simp [oneZ,atN,evalPow,sigma,Rat.add_zero]⟩
  obtain ⟨z,m,w,t⟩:=p _ e
  exact ⟨z,List.mem_cons_of_mem _ m,w,t⟩

theorem layout (s : Schedule B u l) (env : Supplied B Z N M) (pos : 0<N)
    (nd : r.Nodup) (len : l.length≤r.length) (idx : r=List.range k) :
    ∃ W, Layout r N u M B l Z W := by
  induction s with
  | base =>
    refine ⟨[],rfl,fun _ _=>.start,?_⟩
    intro x m
    obtain ⟨p,mem,b,e⟩:=env x (m.resolve_right (List.not_mem_nil))
    refine ⟨neutral p,?_,(neutral_val ..).trans e,?_⟩
    · simpa using neutral_bound r u 0 b pos
    intro q v
    rw [neutral_lift]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
  | @push a b x l prev ha hb gate ih =>
    obtain ⟨W,lw,C,R⟩:=ih (by simp only [List.length_cons] at len;omega)
    obtain ⟨w,hw,ew,mw⟩:=R _ ha
    obtain ⟨p,hp,ep,mp⟩:=R _ hb
    obtain ⟨m,n,g⟩:=gate
    have j : l.length∈r := by
      rw [idx,List.mem_range]
      rw [idx,List.length_range,List.length_cons] at len
      exact len
    have t : ShiftAt r (some l.length) := by intro i e;cases e;exact j
    let f:=bumpRow w m (some l.length) ++ bumpRow p n (some l.length)
    have e (q : Int) (v : Vec Nat) : liftedRow r N u q v f=
        scaleP (m.asMon (u l.length) (v l.length)) (liftedRow r N u q v w) ++
        scaleP (n.asMon (u l.length) (v l.length)) (liftedRow r N u q v p) := by
      unfold liftedRow f
      rw [packet_append,hw.shift_poly _ t nd,hp.shift_poly _ t nd]
      rfl
    refine ⟨f::W,by simp [lw],?_,?_⟩
    · intro q v
      rw [List.map_cons,e]
      exact .push (C _ _) (mw _ _) (mp _ _) (m.signed _) (n.signed _)
    intro y hy
    by_cases h:y=x
    · subst y
      refine ⟨f,?_,?_,fun _ _=>List.mem_append_right _ List.mem_cons_self⟩
      · rw [List.length_cons,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
        exact (hw.shift_aux m j nd).append (hp.shift_aux n j nd)
      unfold val f
      rw [evalPow_append,hw.shift_eval _ t nd,hp.shift_eval _ t nd,ew,ep]
      exact g
    have h' : y∈1::B ∨ y∈l := hy.imp_right (fun a=>(List.mem_cons.mp a).resolve_left h)
    obtain ⟨b,r,e,s⟩:=R _ h'
    refine ⟨b,r.mono (by simp) ?_,e,?_⟩
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by simp))
    intro q v
    exact List.mem_append.mpr ((List.mem_append.mp (s _ _)).imp_right (List.mem_cons_of_mem _))

/-- A dimension-k denominator bound from any bank run with at most k
    additional gates. The target height D need not bound bank heights. -/
theorem lift_cut (s : FreeCut.Run B l) (out : z∈l) (env : Supplied B Z N M)
    (hz : Height goal D) (eq : atN goal N=(z:Rat))
    (len : l.length≤k) (hk : k≤5) (large : Room k L N)
    (mass : M*2^k+D≤2^L) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ ∃ W, Chain (Printed N q Z) W ∧
      W.length≤k ∧ ∃ w∈Printed N q Z++W, Poly.Equal (lifted goal N q) w := by
  obtain ⟨u,p⟩:=schedule s
  obtain ⟨W,lw,c,a⟩:=layout p env large.1 (r:=List.range k) List.nodup_range
    (by simpa using len) rfl
  obtain ⟨w,b,e,m⟩:=a z (.inr out)
  have B:=b.mono len (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) len))
  obtain ⟨q,n,h,safe,v,y⟩:=lift_one List.nodup_range (Nat.le_of_eq List.length_range) hk
    large mass B hz (e.trans eq.symm)
  exact ⟨q,n,h,safe,_,c _ v,by simpa [lw] using len,_,m _ _,y⟩

#print axioms lift_one
#print axioms lift_cut
end FiniteShift.Tiny
