import BiDomain
import BgGlobal

/- Transfer of the eleven-bit result to networks with at most 26
   distinct labels. All larger coefficients and all shifts are allowed. -/
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

open WordBits.ByCase

def Exact26 (b:Int) (f:Cell→Int) (l:Net) :=
  26*b+42≤total f l ∧
    (total f l=26*b+42→(labels l).Perm augmented ∧ AtDepth l 6)

structure Outcome (b:Int) (f:Cell→Int) (l:Net) : Prop where
  budget:min (25*b+59) (26*b+42)≤total f l
  one:l.length=26→Exact26 b f l ∨
    ∃a∈l,2048≤a.z ∧ a.x∈pool ∧ a.y∈pool ∧ ¬useful l a.z ∧
      Discount b a (f a) ∧ 25*b+59+f a≤total f l

theorem unbounded (s:Feasible26 l) (r:Rates b f l)
    (narrow:Fits l 11→l.length=26→Exact26 b f l) : Outcome b f l:=by
  rcases s.size with u|u
  · have:=only25 s u r
    exact ⟨by omega,fun h=>by omega⟩
  suffices v:Exact26 b f l ∨
      ∃a∈l,2048≤a.z ∧ a.x∈pool ∧ a.y∈pool ∧ ¬useful l a.z ∧
        Discount b a (f a) ∧ 25*b+59+f a≤total f l by
    refine ⟨?_,fun _=>v⟩
    rcases v with z|⟨a,_,_,_,_,_,d,t⟩
    · have:=z.1;omega
    have:=d.2.2;omega
  rcases s.split with fit|⟨a,o⟩
  · exact .inl (narrow fit u)
  rcases o.lower r with h|⟨d,q,p⟩
  · exact .inl ⟨Int.le_of_lt h,fun e=>by omega⟩
  exact .inr ⟨a,o.mem,o.high,o.up.x,o.up.y,q,d,p⟩

theorem Outcome.used (o:Outcome b f l) (k:l.length=26) (u:Used l) : Exact26 b f l:=by
  rcases o.one k with h|⟨a,m,w,_,_,q,_⟩
  · exact h
  exact (q (u _ m (fun y=>no_high w (target y)))).elim

theorem extend (s:Feasible26 l) (r:Rates b f l) (g:Global b f) : Outcome b f l:=
  unbounded s r (fun fit=>g.one _ ⟨s.1,fit,s.2.1⟩)

def Reserve (b d:Int) (f:Cell→Int) (l:Net) : Prop :=
  ∀a∈l,2048≤a.z→a.x∈pool→a.y∈pool→Discount b a (f a)→d≤f a

theorem Outcome.retain (o:Outcome b f l) (k:l.length=26) (r:Reserve b d f l) :
    min (25*b+59+d) (26*b+42)≤total f l:=by
  rcases o.one k with h|⟨a,m,w,x,y,_,q,t⟩
  · have:=h.1;omega
  have:=r _ m w x y q
  omega

theorem Outcome.ordinary (o:Outcome b f l) (k:l.length=26)
    (r:Reserve b (b-1) f l) : Exact26 b f l:=by
  rcases o.one k with h|⟨a,m,w,x,y,_,q,t⟩
  · exact h
  have:=r _ m w x y q
  exact ⟨by omega,fun e=>by omega⟩

theorem total_increase {g:Cell→Int} (m:∀c∈l,f c≤g c) : total f l≤total g l:=by
  induction l with
  | nil=>exact Int.le_refl _
  | cons c t ih=>
    rw [total_cons,total_cons]
    exact Int.add_le_add (m c List.mem_cons_self) (ih fun _ h=>m _ (List.mem_cons_of_mem _ h))

theorem Exact26.increase {g:Cell→Int} (o:Exact26 b f l) (m:∀c∈l,f c≤g c) : Exact26 b g l:=by
  have:=total_increase m
  have:=o.1
  exact ⟨by omega,fun h=>o.2 (by omega)⟩

/-- An exact minimum with no bound on stored labels or exponents.
    For the 26-gate minimum the auxiliary label must actually be read.
    For the budget minimum there is no such requirement. -/
structure Frontier (b:Int) (f:Cell→Int) : Prop where
  small:Achieved f lp25 (25*b+59) 25 9
  middle:Achieved f lp26 (26*b+42) 26 6
  used:Used lp26
  all:∀l,Feasible26 l→Outcome b f l

theorem frontier (g:Global b f) (p:∀l,Feasible26 l→Rates b f l) : Frontier b f:=
  ⟨g.small,g.middle,used26,fun t s=>extend s (p t s) g⟩

theorem Frontier.minimum (r:Frontier b f) :
    (∀l,Feasible26 l→min (25*b+59) (26*b+42)≤total f l) ∧
    (∃l,Feasible26 l ∧ total f l=min (25*b+59) (26*b+42)) ∧
    (∀l,Feasible26 l→l.length=26→Used l→Exact26 b f l) ∧
    Feasible26 lp26 ∧ lp26.length=26 ∧ Used lp26 ∧ total f lp26=26*b+42 ∧ Depth lp26 6:=by
  have a:=r.small
  have m:=r.middle
  have sm:Feasible26 lp25:=⟨a.feasible.1,a.feasible.2.2,by rw [a.len];decide⟩
  have md:Feasible26 lp26:=⟨m.feasible.1,m.feasible.2.2,Nat.le_of_eq m.len⟩
  refine ⟨fun t s=>(r.all t s).budget,?_,fun t s=>(r.all t s).used,
    md,m.len,r.used,m.bill,m.height⟩
  by_cases h:17≤b
  · exact ⟨lp25,sm,by rw [a.bill];omega⟩
  exact ⟨lp26,md,by rw [m.bill];omega⟩

#print axioms Frontier.minimum
end LP.Wide
