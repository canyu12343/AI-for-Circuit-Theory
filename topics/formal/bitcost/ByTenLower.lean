import ByTenDouble
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

variable {B:Int} {f:Cell→Int}

def directCost (w:Nat) (B:Int):Int := 10*B+10*w-90
def blockCost (w:Nat) (B:Int):Int := 11*B+4*w-36
def pairCost (w:Nat) (B:Int):Int := 12*B+2*w-2
def envelope (w:Nat) (B:Int):Int := min (directCost w B) (min (blockCost w B) (pairCost w B))

def lowerSwitch (w:Nat):Int := 2*(w:Int)-34
def upperSwitch (w:Nat):Int := 6*(w:Int)-54

def allowed (w:Nat) (B:Int) (m:Nat) : Prop :=
  (m=10 ∧ upperSwitch w≤B) ∨
  (m=11 ∧ lowerSwitch w≤B ∧ B≤upperSwitch w) ∨
  (m=12 ∧ B≤lowerSwitch w)

theorem order (hw:38≤w) :
    (w:Int)<lowerSwitch w ∧ lowerSwitch w<upperSwitch w:=by
  unfold lowerSwitch upperSwitch;omega

theorem lines (hw:38≤w) (B:Int) :
    (directCost w B=envelope w B ↔ upperSwitch w≤B) ∧
    (blockCost w B=envelope w B ↔ lowerSwitch w≤B ∧ B≤upperSwitch w) ∧
    (pairCost w B=envelope w B ↔ B≤lowerSwitch w):=by
  unfold envelope directCost blockCost pairCost upperSwitch lowerSwitch
  omega

theorem direct_eq (hw:w=a+18) (B:Int) : priceK a 10 B=directCost w B:=by
  unfold priceK directCost;omega

theorem single_eq (w:Nat) (B:Int) : cost w 10 2 B=blockCost w B:=by
  change ((10:Nat)+1:Int)*B+need w 4 3=_
  unfold need blockCost
  omega

theorem double_eq (w:Nat) (B:Int) : price2 10 w B=pairCost w B:=rfl

theorem reduced_total (f:Cell→Int) (l:Net) :
    total (fun c=>f c-1) l=total f l-l.length:=by
  induction l with
  | nil=>simp [total]
  | cons c l ih=>
    rw [total_cons,total_cons,List.length_cons,ih];omega

/-- Duplicate gates strictly increase cost even if they are available
    at different layers. We only need earliest times of their labels. -/
theorem cut {xs:List Int} (lg:2≤w) (hn:w≤n) (hb:(w:Int)≤B) (p:AddRight n B f)
    (ok:Solves g xs) (fit:Fits g w) (st:Timed g 2) :
    ∃l:Net,Solves l xs ∧ Fits l w ∧ Staged l 2 ∧ (1::labels l).Nodup ∧
      l.length≤g.length ∧ total f l+g.length≤total f g+l.length:=by
  obtain ⟨s,reach⟩:=st
  obtain ⟨l,h,cover⟩:=supply ok.1 reach ok.2
  have nd:=nd_cells (List.nodup_cons.mp h.nd).2
  refine ⟨l,⟨h.legal,cover⟩,fun c m=>fit c (h.sub m),
    ⟨s,reach.1,h.lv⟩,h.nd,nd.length_le_of_subset h.sub,?_⟩
  have nn:∀c∈g,0≤f c-1:=by
    intro c m
    have:=Int.le_trans (tariff_pos (ok.1.proper (by omega) hn fit m) lg hb) (p.1 c)
    omega
  have e:=sum_subset (f:=fun c=>f c-1) nn h.sub nd
  rw [reduced_total,reduced_total] at e
  omega

theorem lower_clean (v:Valid a 10) (ha:20≤a) (hw:w=a+18) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (ok:Solves l (targets a 10))
    (fit:Fits l w) (nd:(1::labels l).Nodup) (st:Staged l 2) :
    envelope w B≤total f l ∧ (total f l=envelope w B→allowed w B l.length):=by
  have F:∃s,Frame a 10 n w l s:=by
    obtain ⟨s,_,lv⟩:=st
    exact ⟨s,v,by decide,by omega,hn,ok,fit,nd,lv⟩
  obtain ⟨s,fr⟩:=F
  obtain ⟨d,r,t⟩:=lines (w:=w) (by omega) B
  have rel:envelope w B≤directCost w B ∧ envelope w B≤blockCost w B ∧
      envelope w B≤pairCost w B:=by unfold envelope;omega
  have lo:=least v ok
  by_cases e:l.length=10
  · have x:=total_perm (f:=f) (perm_short v ok (by omega))
    rw [short_price v (by omega) (by decide) (w:=w) (by omega) hn p,direct_eq hw] at x
    exact ⟨by omega,fun eq=>.inl ⟨e,d.mp (x.symm.trans eq)⟩⟩
  by_cases h:l.length=11
  · have one:=(one_helper v (by omega) (by decide) (w:=w) (by omega)
      hn p (D:=2) (by decide)).2 l ok fit st nd h
    rw [single_eq] at one
    exact ⟨by omega,fun eq=>.inr (.inl ⟨h,r.mp (by omega)⟩)⟩
  by_cases z:l.length=12
  · have two:=two_price fr z p
    rw [double_eq] at two
    exact ⟨by omega,fun eq=>.inr (.inr ⟨z,t.mp (by omega)⟩)⟩
  have high:=extra_price fr (by omega) hb p
  rw [double_eq] at high
  exact ⟨by omega,fun eq=>by omega⟩

theorem lower (v:Valid a 10) (ha:20≤a) (hw:w=a+18) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (ok:Solves l (targets a 10))
    (fit:Fits l w) (st:Timed l 2) :
    envelope w B≤total f l ∧ (total f l=envelope w B→allowed w B l.length):=by
  obtain ⟨g,o,u,t,d,len,fee⟩:=cut (by omega) hn hb p ok fit st
  obtain ⟨small,shape⟩:=lower_clean v ha hw hn hb p o u d t
  refine ⟨by omega,?_⟩
  intro same
  rw [show l.length=g.length by omega]
  exact shape (by omega)

#print axioms lines
#print axioms lower
end WordBits.Two
