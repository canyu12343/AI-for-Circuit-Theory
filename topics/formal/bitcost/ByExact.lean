import ByPerm
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

variable {B:Int} {f:Cell→Int} {m h:Nat}

/-- Classification for exactly k+1 words, with no distinctness assumption
    and no assumption on the numerical value of B. -/
theorem equality (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (p:AddRight n B f) (ok:Solves l (targets a k)) (fit:Fits l w) (len:l.length=k+1) :
    total f l=priceS w k B ↔ ∃m,m<k ∧ l.Perm (centered a k m):=by
  constructor
  · intro e
    exact (normalize_tariff v ha hk hw hn p ok fit len (Int.le_of_eq e)).shape
  rintro ⟨m,hm,perm⟩
  rw [total_perm (f:=f) perm]
  exact centered_cost ha hw hn hm p

theorem index_unique (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hm:m<k) (hh:h<k) (perm:(centered a k m).Perm (centered a k h)) : m=h:=by
  have root:=(centered_built ha hw hn hm).center
  have h':=(centered_match v ha hk hw hn hh).2
  have:=h'.direct (perm.subset root);omega

theorem tariff_pos (g:Proper n w c) (lg:2≤w) (hb:(w:Int)≤B) : 1≤tariff n B c:=by
  have gp:=g.gain_le
  have cap:=g.p
  have lo:=g.low
  unfold tariff
  by_cases root:c.z=1
  · by_cases pg:0<gain n c
    · obtain ⟨_,_,rule⟩:=shift_form g pg
      have py:=g.right.1
      have px:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
      have posp:=pos c.p
      have proper:c.p<w:=by
        by_cases ge:w≤c.p
        · have:=up ge
          have:=g.right.2.2
          rcases rule with h|h <;> omega
        omega
      have eq:=g.balance
      have zero:carry n c=0:=by
        have m:=monotone g.two g.out.1 (show c.z≤c.y by omega)
        have r:c.r=0:=by rcases g.ok.1 with r|r <;> omega
        unfold carry;split <;> omega
      omega
    omega
  have:=(g.out.range (by have:=g.out.1;omega)).2.2.1
  omega

theorem less_one (f:Cell→Int) (l:Net) : total (fun c=>f c-1) l=total f l-l.length:=by
  induction l with
  | nil=>rfl
  | cons c l ih=>rw [total_cons,total_cons,ih,List.length_cons];omega

theorem distinct_best (lg:2≤w) (hn:w≤n) (hb:(w:Int)≤B) (p:AddRight n B f)
    (best:Best w (targets a k) f l) : (1::labels l).Nodup:=by
  apply Classical.byContradiction
  intro dup
  have ng:∀c∈l,0≤f c-1:=by
    intro c m
    have g:=best.1.1.proper (by omega) hn best.2.1 m
    have:=tariff_pos g lg hb
    have:=p.1 c;omega
  obtain ⟨t,leg,ft,lt,sub,cost⟩:=shorten best.1.1 best.2.1 ng dup
  rw [less_one,less_one] at cost
  have:=best.2.2 t ⟨leg,fun _ m=>sub (best.1.2 m)⟩ ft
  omega

def SharpMany (a k n w:Nat) (B:Int) : Prop:=
  ∀{t:Net}, Solves t (targets a k)→Fits t w→(1::labels t).Nodup→k+2≤t.length→
    priceS w k B<total (tariff n B) t

theorem above (v:Valid a k) (hw:w+2=a+2*k) (hn:w≤n) (hb:(w:Int)<B) :
    SharpMany a k n w B:=by
  intro t ok fit nd len
  have lg:=v.large
  have:=Many.lower v (by omega) hn (by omega:(w:Int)≤B) ok fit nd len
  rw [priceS,Int.add_mul,Int.one_mul]
  rw [Int.add_mul] at this
  omega

/-- The two cases can both be optimal on the crossover. -/
def Normal (a k:Nat) (B:Int) (l:Net) : Prop:=
  (threshold a k≤B ∧ l.Perm (short a k)) ∨
  (B≤threshold a k ∧ ∃m,m<k ∧ l.Perm (centered a k m))

theorem normal_iff (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (ok:Solves l (targets a k)) (fit:Fits l w)
    (many:SharpMany a k n w B) :
    Best w (targets a k) f l ↔ Normal a k B l:=by
  have opt:=optimum v ha hk hw hn hb p
  have aprice:=prices v (by omega) hw (show 2≤n by omega) B
  have fprice:=fixed_price p a k
  have cross:=crossing hw B
  constructor
  · intro best
    have nd:=distinct_best (by omega) hn hb p best
    have cost:=opt.certify.2 l best
    by_cases small:l.length≤k
    · have perm:=perm_short v ok small
      have price:=total_perm (f:=f) perm
      exact .inl ⟨by omega,perm⟩
    by_cases eq:l.length=k+1
    · have cert:=normalize_tariff v ha hk hw hn p ok fit eq (by omega)
      have:=(equality v ha hk hw hn p ok fit eq).mpr cert.shape
      exact .inr ⟨by omega,cert.shape⟩
    have:=many ok fit nd (by omega)
    have:=raise_price p l;omega
  intro normal
  have price:total f l=min (priceK a k B) (priceS w k B):=by
    rcases normal with ⟨h,perm⟩|⟨h,m,hm,perm⟩
    · have:=total_perm (f:=f) perm;omega
    have:=total_perm (f:=f) perm
    have:=centered_cost ha hw hn hm p
    omega
  exact ⟨ok,fit,fun t s ft=>by rw [price];exact opt.2 t s ft⟩

theorem all_above (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)<B) (p:AddRight n B f) (ok:Solves l (targets a k)) (fit:Fits l w) :
    Best w (targets a k) f l ↔ Normal a k B l:=
  normal_iff v ha hk hw hn (by omega) p ok fit (above v hw hn hb)

#print axioms equality
#print axioms index_unique
#print axioms all_above

end WordBits.ByCase
