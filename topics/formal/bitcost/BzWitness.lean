import BzPot
import ByStages

namespace WordBits.Lowpass
open WordBits.ByCase
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
variable {T:List Int} {l:Net} {B:Int} {f:Cell→Int} {s:Int→Nat} {D n:Nat}

def edge (s:Int→Nat) (D:Nat) (c:Cell) : Bool :=
  safe c && ready c.x && ready c.y && ready c.z &&
  decide (0<c.p ∧ c.r=0 ∧ 0<c.z ∧ c.z%2=1 ∧ c.op.apply (2^c.p*c.x) c.y=2^c.r*c.z ∧
          c.z<2^11 ∧ c.p≤11 ∧ 2^c.p*c.x<2^12 ∧ 2^c.r*c.z<2^12 ∧
          max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D)

def chain (s:Int→Nat) (D:Nat) : Net→Bool
  | []=>true
  | c::t=>chain s D t && edge s D c && decide (c.x∈1::labels t ∧ c.y∈1::labels t)

structure Built (s:Int→Nat) (D:Nat) (l:Net) (B:Int) (f:Cell→Int) : Prop where
  legal:Legal l
  fits:Fits l 11
  layers:∀c∈l,max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D
  left:∀c∈l,c.r=0
  value:total f l=(l.length:Int)*B+total offset l

theorem verified (hn:5≤n) (cost:AddRight n B f)
    (v:chain s D l=true) : Built s D l B f:=by
  induction l with
  | nil=>exact ⟨.base,by simp [Fits],by simp,by simp,by simp [total]⟩
  | cons c t ih=>
    rw [chain] at v
    obtain ⟨g,k⟩:=Bool.and_eq_true_iff.mp v
    obtain ⟨h,e⟩:=Bool.and_eq_true_iff.mp g
    have prior:=ih h
    obtain ⟨x,y⟩:=of_decide_eq_true k
    simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨saf,r1⟩,r2⟩,r3⟩,p,r,a,o,eq,b,d,j,k,i⟩:=e
    refine ⟨.step prior.legal x y ⟨.inl ⟨p,r⟩,a,o,eq⟩,
      insert prior.fits ⟨b,d,by omega,j,k⟩,?_,?_,?_⟩
    · intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact i
      exact prior.layers u m
    · intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact r
      exact prior.left u m
    rw [total_cons,total_cons,prior.value,cost.2 c r,tariff,delta_exact hn r1 r2 r3 saf,
      List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

def makes (T:List Int) (l:Net) := T.all (fun x=>decide (x∈1::labels l))

theorem built_solves (b:Built s D l B f) (t:makes T l=true) : Solves l T:=
  ⟨b.legal,fun x m=>of_decide_eq_true (List.all_eq_true.mp t x m)⟩

def lay26 (z:Int) : Nat :=
  if z=101 ∨ z=61 ∨ z=613 ∨ z=93 then eta26 z+1 else eta26 z

theorem chain25 : chain eta25 9 lp25=true:=by decide +kernel
theorem chain26 : chain lay26 6 lp26=true:=by decide +kernel
theorem makes25 : makes filter15 lp25=true:=by decide +kernel
theorem makes26 : makes augmented lp26=true:=by decide +kernel
theorem offset25 : total offset lp25=59:=by decide +kernel
theorem offset26 : total offset lp26=42:=by decide +kernel

theorem witness25 (hn:5≤n) (cost:AddRight n B f) :
    Solves lp25 filter15 ∧ Fits lp25 11 ∧ Staged lp25 9 ∧
    (∀c∈lp25,c.r=0) ∧ lp25.length=25 ∧ total f lp25=25*B+59:=by
  have h:=verified hn cost chain25
  refine ⟨built_solves h makes25,h.fits,⟨_,by decide,h.layers⟩,h.left,rfl,?_⟩
  rw [h.value,offset25]
  rfl

theorem witness26 (hn:5≤n) (cost:AddRight n B f) :
    Solves lp26 augmented ∧ Fits lp26 11 ∧ Staged lp26 6 ∧
    (∀c∈lp26,c.r=0) ∧ lp26.length=26 ∧ total f lp26=26*B+42:=by
  have h:=verified hn cost chain26
  refine ⟨built_solves h makes26,h.fits,⟨_,by decide,h.layers⟩,h.left,rfl,?_⟩
  rw [h.value,offset26]
  rfl

#print axioms witness25
#print axioms witness26
end WordBits.Lowpass
