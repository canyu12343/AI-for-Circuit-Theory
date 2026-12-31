import ByTenLower
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

variable {B:Int} {f:Cell→Int}

def OptimalLength (a w:Nat) (f:Cell→Int) (m:Nat) : Prop :=
  ∃l:Net,Solves l (targets a 10) ∧ Fits l w ∧ Timed l 2 ∧ l.length=m ∧
    ∀g:Net,Solves g (targets a 10)→Fits g w→Timed g 2→total f l≤total f g

theorem witness (v:Valid a 10) (ha:20≤a) (hw:w=a+18) (hn:w≤n)
    (p:AddRight n B f) (choice:allowed w B m) :
    ∃l:Net,Solves l (targets a 10) ∧ Fits l w ∧ Staged l 2 ∧ l.length=m ∧
      total f l=envelope w B:=by
  obtain ⟨d,r,t⟩:=lines (w:=w) (by omega) B
  have eq:w+2=a+2*10:=by omega
  rcases choice with ⟨rfl,y⟩|⟨rfl,y⟩|⟨rfl,y⟩
  · obtain ⟨ok,fit,len⟩:=(both v.large (Nat.le_of_eq eq.symm)).1
    obtain ⟨s,z,g⟩:=(short_depth (a:=a) (k:=10) (by omega) (by decide)).1
    have st:Levels (short a 10) s 1:=g
    refine ⟨_,ok,fit,⟨s,z,st.enlarge (by decide)⟩,len,?_⟩
    rw [short_price v (by omega) (by decide) eq hn p,direct_eq hw,d.mpr y]
  · obtain ⟨l,ok,fit,st,_,len,price⟩:=(one_helper v (by omega) (by decide)
      eq hn p (D:=2) (by decide)).1
    exact ⟨l,ok,fit,st,len,by rw [price,single_eq,r.mpr y]⟩
  obtain ⟨o,ft,_⟩:=double_base ha hw hn
  exact ⟨_,o,ft,double_stage ha,double_len a,by rw [double_price ha hw hn p,double_eq,t.mpr y]⟩

/-- Complete three-line minimum and complete set of attaining
    word counts, including both crossover prices. -/
theorem classification (v:Valid a 10) (ha:20≤a) (hw:w=a+18) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) :
    Exact a 10 w 2 f (envelope w B) ∧
    ∀m:Nat,OptimalLength a w f m ↔ allowed w B m:=by
  have choose:∃m,allowed w B m:=by
    by_cases x:upperSwitch w≤B
    · exact ⟨10,.inl ⟨rfl,x⟩⟩
    by_cases y:B≤lowerSwitch w
    · exact ⟨12,.inr (.inr ⟨rfl,y⟩)⟩
    exact ⟨11,.inr (.inl ⟨rfl,by omega,by omega⟩)⟩
  obtain ⟨_,tag⟩:=choose
  obtain ⟨l,o,t,d,_,e⟩:=witness v ha hw hn p tag
  have best:∀g:Net,Solves g (targets a 10)→Fits g w→Timed g 2→envelope w B≤total f g:=
    fun _ ok z st=>(lower v ha hw hn hb p ok z st).1
  refine ⟨⟨⟨l,o,t,d,e⟩,best⟩,?_⟩
  intro m
  constructor
  · rintro ⟨g,ok,fit,st,rfl,minimal⟩
    have:=minimal l o t (timed d)
    obtain ⟨lo,hit⟩:=lower v ha hw hn hb p ok fit st
    exact hit (by omega)
  intro h
  obtain ⟨g,ok,fit,st,len,fee⟩:=witness v ha hw hn p h
  exact ⟨g,ok,fit,timed st,len,fun x u r q=>Int.le_trans
    (Int.le_of_eq fee) (best x u r q)⟩

theorem ten_targets (ea:a%2=0) (ha:20≤a) (hw:w=a+18) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) :
    Exact a 10 w 2 f (min (10*B+10*w-90) (min (11*B+4*w-36) (12*B+2*w-2))) ∧
    ∀m:Nat,OptimalLength a w f m ↔
      (m=10 ∧ 6*(w:Int)-54≤B) ∨
      (m=11 ∧ 2*(w:Int)-34≤B ∧ B≤6*(w:Int)-54) ∨
      (m=12 ∧ B≤2*(w:Int)-34):=
  classification ⟨by omega,ea,by omega⟩ ha hw hn hb p

theorem at_38 (hn:38≤n) (p:AddRight n 38 f) :
    Exact 20 10 38 2 f 530 ∧ ∀m:Nat,OptimalLength 20 38 f m ↔ m=12:=by
  obtain ⟨best,opts⟩:=ten_targets (a:=20) (by decide) (by decide) (by decide) hn (by decide) p
  exact ⟨best,fun m=>by rw [opts];omega⟩

theorem at_42 (hn:38≤n) (p:AddRight n 42 f) :
    Exact 20 10 38 2 f 578 ∧ ∀m:Nat,OptimalLength 20 38 f m ↔ m=11 ∨ m=12:=by
  obtain ⟨best,opts⟩:=ten_targets (a:=20) (by decide) (by decide) (by decide) hn (by decide) p
  exact ⟨best,fun m=>by rw [opts];omega⟩

theorem at_174 (hn:38≤n) (p:AddRight n 174 f) :
    Exact 20 10 38 2 f 2030 ∧ ∀m:Nat,OptimalLength 20 38 f m ↔ m=10 ∨ m=11:=by
  obtain ⟨best,opts⟩:=ten_targets (a:=20) (by decide) (by decide) (by decide) hn (by decide) p
  exact ⟨best,fun m=>by rw [opts];omega⟩

/-- At depth two and k≥10, comparison with the sharper lower bound
    for two helpers extends the range of the block formula. -/
theorem broad (v:Valid a k) (many:10≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (budget:inc w k 2≤B+2*w-2) :
    Exact a k w 2 f (min (priceK a k B) (cost w k 2 B)):=by
  have:=v.span
  have ha:6≤a:=by omega
  have s:=(both v.large (Nat.le_of_eq hw.symm)).1
  have t:=one_helper v ha (by omega) hw hn p (D:=2) (by decide)
  have sk:=short_price v ha (by omega) hw hn p
  constructor
  · rcases Int.le_total (priceK a k B) (cost w k 2 B) with u|u
    · obtain ⟨r,e,g⟩:=(short_depth ha (show 3≤k by omega)).1
      have b:Levels (short a k) r 1:=g
      exact ⟨_,s.1,s.2.1,⟨r,e,b.enlarge (by decide)⟩,by omega⟩
    obtain ⟨l,o,f',d,_,_,fee⟩:=t.1
    exact ⟨l,o,f',d,by omega⟩
  intro g ok fit st
  obtain ⟨l,o,f',d,nd,fee⟩:=select_clean (by omega) hn hb p ok fit st
  rcases Nat.lt_trichotomy l.length (k+1) with less|same|more
  · have:=total_perm (f:=f) (perm_short v o (by omega));omega
  · have:=t.2 l o f' d nd same;omega
  obtain ⟨r,_,lv⟩:=d
  have F:Frame a k n w l r:=⟨v,many,hw,hn,o,f',nd,lv⟩
  have sharp:price2 k w B≤total f l:=by
    by_cases e:l.length=k+2
    · exact two_price F e p
    exact Int.le_of_lt (extra_price F (by omega) hb p)
  rw [price2,Int.add_mul] at sharp
  unfold cost
  rw [Int.add_mul,Int.one_mul]
  omega

#print axioms classification
#print axioms ten_targets
#print axioms at_38
#print axioms at_42
#print axioms at_174
#print axioms broad
end WordBits.Two
