import QfExpand
import McFree

/- From the circuit, with no supplied graph or width restrictions, to a
   Laurent program with a bounded denominator. Every target is reset. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open RootThree Gap
abbrev V := List Int
abbrev Cells := List Poly

def oneZ : PolyZ := [(1,0)]

def plusS : Mult := ⟨1,1,.inl rfl,.inr rfl⟩
def negS : Mult := ⟨-1,1,.inr rfl,.inr rfl⟩
def plus1 : Mult := ⟨1,0,.inl rfl,.inl rfl⟩

variable {x y z : Int} {l T : V} {N k M L : Nat}
  {u v : Vec Nat} {P : Int → PolyZ} {q : Int}

def StepAt (x y z s : Int) :=
  ∃ a b : Mult, a.rat s*(x:Rat)+b.rat s*(y:Rat)=(z:Rat)

theorem step_first (e : Sc x y z) : ∃ s, StepAt x y z s := by
  obtain ⟨p,_,h⟩:=e
  have a : plusS.rat p=tw p := by simp [Mult.rat,plusS]
  have b : negS.rat p= -tw p := by simp [Mult.rat,negS];grind only
  have c : plus1.rat p=1 := by simp [Mult.rat,plus1]
  have d : minus.rat p= -1 := by simp [Mult.rat,minus]
  have f : (((2:Int)^p*x:Int):Rat) = tw p*(x:Rat) := by
    simp [tw,Rat.intCast_mul,Rat.intCast_pow,Rat.zpow_natCast]
  refine ⟨p,?_⟩
  rcases h with h|h|h
  · refine ⟨plusS,minus,?_⟩
    rw [a,d,←f,h,Rat.intCast_add]
    grind only
  · refine ⟨negS,plus1,?_⟩
    rw [b,c,Rat.neg_mul,←f,h,Rat.intCast_sub]
    grind only
  refine ⟨plusS,plus1,?_⟩
  rw [a,c,←f,h,Rat.intCast_sub]
  grind only

theorem qmul_sub (a b c : Rat) : a*(b-c)=a*b-a*c := by grind only

theorem step_shift (h : Gate x y z) : ∃ s,StepAt x y z s := by
  rcases h with h|h|h
  · exact step_first h
  · obtain ⟨s,a,b,e⟩:=step_first h
    exact ⟨s,b,a,by rw [Rat.add_comm];exact e⟩
  obtain ⟨p,_,e⟩:=h
  have a : plusS.rat (-(p:Int))=tw (-p) := by simp [Mult.rat,plusS]
  have b : negS.rat (-(p:Int))= -tw (-p) := by simp [Mult.rat,negS];grind only
  have c : tw (-(p:Int))*tw p=1 := by rw [←tw_add,show -(p:Int)+p=0 by omega,tw_zero]
  have f : (((2:Int)^p*z:Int):Rat) = tw p*(z:Rat) := by
    simp [tw,Rat.intCast_mul,Rat.intCast_pow,Rat.zpow_natCast]
  refine ⟨-(p:Int),?_⟩
  rcases e with h|h|h
  · refine ⟨plusS,plusS,?_⟩
    rw [a,←Rat.mul_add,←Rat.intCast_add,←h,f,←Rat.mul_assoc,c,Rat.one_mul]
  · refine ⟨plusS,negS,?_⟩
    rw [a,b,Rat.neg_mul,←Rat.sub_eq_add_neg,←qmul_sub,←Rat.intCast_sub,←h,f,
      ←Rat.mul_assoc,c,Rat.one_mul]
  refine ⟨negS,plusS,?_⟩
  rw [a,b,Rat.add_comm,Rat.neg_mul,←Rat.sub_eq_add_neg,←qmul_sub,
      ←Rat.intCast_sub,←h,f,←Rat.mul_assoc,c,Rat.one_mul]

theorem count_earlier (T l : V) (x : Int) :
    (Extra T (x::l)).length=(Extra T l).length+(if x∈T then 0 else 1) := by
  by_cases m:x∈T <;> simp [Extra,m]

inductive Plan (T : V) (u : Vec Nat) : V→Prop
  | base : Plan T u []
  | push {l : V} {a b x s : Int} (prev : Plan T u l)
      (ha : a ∈ 1::l) (hb : b ∈ 1::l) (gate : StepAt a b x s)
      (pos : 0<x) (sel : x∉T → s=u (Extra T l).length) : Plan T u (x::l)

theorem Plan.extend (p : Plan T u l)
    (g : ∀ j, j<(Extra T l).length → u j=v j) : Plan T v l := by
  induction p with
  | base => exact .base
  | @push l a b x s _ m e w h z ih =>
    rw [count_earlier] at g
    refine .push (ih (fun j hj => g j (by omega))) m e w h ?_
    intro n
    rw [z n,g _ (by rw [ite_eq_right n];omega)]

theorem plan (T : V) (p : Circuit l) : ∃ u,Plan T u l := by
  induction p with
  | root => exact ⟨fun _=>0,.base⟩
  | @push a b x l _ m e w h _ ih =>
    obtain ⟨u,hu⟩:=ih
    obtain ⟨s,g⟩:=step_shift w
    let v:=fun i=>if i=(Extra T l).length then s else u i
    have p:Plan T v l:=hu.extend (fun j d=>by simp [v,show j≠(Extra T l).length by omega])
    exact ⟨v,.push p m e g h (fun _=>by simp [v])⟩

def nonzero (p : Poly) := ∃ i,Poly.coeff p i ≠ 0

inductive Formal : Cells → Prop
  | base : Formal [[1]]
  | step {l : Cells} {x y out : Poly} {a b : Mon}
      (prev : Formal l) (hx : x∈l) (hy : y∈l)
      (ha : SignedPower a.r) (hb : SignedPower b.r)
      (eq : Poly.Equal out (scaleP a x ++ scaleP b y))
      (nz : nonzero out) : Formal (out::l)

def Table (P : Int → PolyZ) (T : V) (N M : Nat) : Prop :=
  1 ∉ T ∧ ∀ x∈T,Height (P x) M ∧ atN (P x) N=(x:Rat)

def Ready (r : List Nat) (N M : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat)
    (P : Int→PolyZ) (T l : V) (G : Cells) : Prop :=
  ∀ x∈1::l, ∃ w : Row, BoundRow r N u w (Extra T l).length (M*2^(Extra T l).length) ∧
    val r N u w=(x:Rat) ∧ liftedRow r N u q v w∈G ∧ (x∈T → w=neutral (P x))


theorem packet_live {S : Type} (a p rate : S → Int) {w : List S}
    (nz : evalPow w a p ≠ 0) : nonzero (packet w a p rate) := by
  apply Classical.byContradiction
  intro h
  have none : Poly.Equal (packet w a p rate) [] := fun i =>
    Classical.byContradiction (fun e=>h ⟨i,e⟩)
  have he (s : List S) : Poly.test (packet s a p rate) (fun _=>1) = evalPow s a p := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [packet,List.map_cons,Poly.test,Mon.test,evalPow,sigma_cons] at ih ⊢
      rw [ih,Rat.mul_one]
  apply nz
  rw [←he, none.testEq]
  rfl

variable {r : List Nat} {G : Cells} {w : Row} {z0 : Poly}

theorem Ready.extend (ready : Ready r N M u q v P T l G) (he : 0<x)
    (b : BoundRow r N u w (Extra T (x::l)).length (M*2^(Extra T (x::l)).length))
    (e : val r N u w=(x:Rat)) (exactLabel : x∈T → w=neutral (P x))
    (new : liftedRow r N u q v w=z0) :
    nonzero z0 ∧ Ready r N M u q v P T (x::l) (z0::G) := by
  subst z0
  constructor
  · apply packet_live
    change val r N u w ≠ 0
    rw [e]
    intro eq
    have d : (x:Rat)=((0:Int):Rat) := eq
    have:=Rat.intCast_inj.mp d
    omega
  intro i m
  by_cases t:i=x
  · subst i
    exact ⟨_,b,e,List.mem_cons_self,exactLabel⟩
  have k : i∈1::l := by simp only [List.mem_cons] at m ⊢; grind only
  obtain ⟨p,hp,f,m',a⟩:=ready _ k
  have l' : (Extra T l).length≤(Extra T (x::l)).length := by rw [count_earlier];omega
  exact ⟨p,hp.mono l' (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) l')),f,
    List.mem_cons_of_mem _ m',a⟩

theorem Ready.base (r : List Nat) (u v : Vec Nat) (q : Int) (P : Int → PolyZ)
    (h : 1∉T) (m : 1≤M) (nn : 0<N) : Ready r N M u q v P T [] [[1]] := by
  intro x mem
  rw [List.mem_singleton] at mem
  subst x
  have hp : Height oneZ M := by simp [Height,oneZ];exact m
  refine ⟨neutral oneZ,?_,by simp [oneZ,atN,evalPow,sigma,Rat.add_zero],?_,fun f => (h f).elim⟩
  · simpa [Extra] using neutral_bound r u 0 hp nn
  simp [oneZ,lifted,packet,show (1 : Mon) = Mon.mk 1 0 from rfl]

theorem budget_light {h : Nat} (lt : h≤k) (e : M*(2^(k+1)+1)≤2^L) :
    M*2^h + M*2^h + M ≤ 2^L := by
  have g : M*2^h ≤ M*2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt)
  rw [Nat.pow_succ, Nat.mul_add,← Nat.mul_assoc,Nat.mul_one] at e
  omega

theorem lift_plan (p : Plan T u l) (model : Table P T N M)
    (m : 1≤M) (nn : 0<N) (rows : M*(2^(k+1)+1)≤2^L)
    (h : (Extra T l).length≤k)
    (rates : Universal (List.range k) N L u q v) :
    ∃ G : Cells, Formal G ∧ G.length=l.length+1 ∧ Ready (List.range k) N M u q v P T l G := by
  induction p with
  | base => exact ⟨_,.base,rfl,.base _ _ _ _ _ model.1 m nn⟩
  | @push l a b x s _ ha hb g pos sel ih =>
    rw [count_earlier] at h
    have le : (Extra T l).length ≤ k := by omega
    obtain ⟨G,f,len,d⟩:=ih le
    obtain ⟨a',pa,ea,ia,_⟩:=d _ ha
    obtain ⟨b',pb,eb,ib,_⟩:=d _ hb
    obtain ⟨c,d',eq⟩:=g
    rw [←ea,←eb] at eq
    by_cases t:x∈T
    · obtain ⟨height,atx⟩:=model.2 x t
      let w:=neutral (P x)
      have z : val (List.range k) N u w=(x:Rat) := (neutral_val ..).trans atx
      have bound := neutral_bound (List.range k) u (Extra T l).length height nn
      obtain ⟨shift,H⟩:=universal_output rates List.nodup_range pa pb bound
        (budget_light le rows) c d' s (eq.trans z.symm)
      have nb : BoundRow (List.range k) N u w (Extra T (x::l)).length (M*2^(Extra T (x::l)).length) := by
        rw [count_earlier,ite_eq_left t,Nat.add_zero]
        exact bound.mono (Nat.le_refl _) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      obtain ⟨nz,r0⟩:=d.extend pos nb z (fun _=>rfl) rfl
      exact ⟨_,.step f ia ib (c.signed s) (d'.signed s) H nz,by simp [len],r0⟩
    rw [ite_eq_right t] at h
    have mh : (Extra T l).length∈List.range k:=List.mem_range.mpr h
    obtain ⟨w,pw,ew,g0⟩:=build_aux List.nodup_range mh pa pb c d' q v
    rw [sel t] at eq
    have z:=ew.trans eq
    have nb : BoundRow (List.range k) N u w (Extra T (x::l)).length (M*2^(Extra T (x::l)).length) := by
      rw [count_earlier, ite_eq_right t,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
      exact pw
    obtain ⟨nz,r0⟩:=d.extend pos nb z (fun u=>(t u).elim) rfl
    have e : Poly.Equal (liftedRow (List.range k) N u q v w)
          (scaleP (c.asMon (u (Extra T l).length) (v (Extra T l).length))
            (liftedRow (List.range k) N u q v a') ++
           scaleP (d'.asMon (u (Extra T l).length) (v (Extra T l).length))
            (liftedRow (List.range k) N u q v b')) := by intro i; rw [g0]
    exact ⟨_,.step f ia ib (c.signed _) (d'.signed _) e nz,by simp [len],r0⟩


def cutMark (k M : Nat) : Nat := (M*(2^(k+1)+1)-1).log2+1
def onset (k M : Nat) := (k+1)*(2*cutMark k M)*size k

theorem cutMark_bound (k M : Nat) : M*(2^(k+1)+1)≤2^cutMark k M := by
  unfold cutMark
  have h:= Nat.lt_log2_self (n:=M*(2^(k+1)+1)-1)
  omega

/-- Complete graph-to-Laurent lift. T indexes distinct numeric targets,
    P supplies the corresponding coefficient/exponent rows. No analogous
    bound on the exponents of the original circuit is assumed. -/
theorem lift_graph (c : Circuit l) (out : Outputs T l) (nd : T.Nodup)
    (model : Table P T N M) (m : 1≤M) (large : onset k M<N)
    (budget : l.length≤T.length+k) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤size k ∧ ∃ G : Cells, Formal G ∧ G.length=l.length+1 ∧
      ∀ x∈T,lifted (P x) N q∈G := by
  have le:= count_extra nd model.1 out
  have l0 : (Extra T l).length ≤ k := by omega
  obtain ⟨u,p⟩ := plan T c
  obtain ⟨q,hq,bq,v,h⟩:=universal u List.nodup_range
    (by simp : (List.range k).length≤k) (L:=cutMark k M) large
  obtain ⟨G,f,n,d⟩:=lift_plan p model m (by omega) (cutMark_bound k M) l0 h
  refine ⟨q,hq,bq,G,f,n,?_⟩
  intro x t
  obtain ⟨w,_,_,e,z⟩:=d _ (out _ t)
  rw [z t,neutral_lift] at e
  exact e

theorem lift_cost (c : FreeCut.Cost T (T.length+k)) (nd : T.Nodup)
    (model : Table P T N M) (m : 1≤M) (large : onset k M<N) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤size k ∧ ∃ G : Cells, Formal G ∧ G.length≤T.length+k+1 ∧
      ∀ x∈T,lifted (P x) N q∈G := by
  obtain ⟨l,w,o,len⟩:=c
  obtain ⟨q,hq,bq,G,f,n,t⟩:=lift_graph w o nd model m large len
  exact ⟨q,hq,bq,G,f,by omega,t⟩

#print axioms lift_graph
#print axioms lift_cost
end Breakpoint
