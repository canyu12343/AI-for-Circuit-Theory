import BxPrune
namespace WordBits
set_option maxHeartbeats 1800000
variable {a k n w:Nat} {g l:Net} {b:Int} {T:List Int} {f:Cell→Int}

def priceK (a k:Nat) (b:Int) := (k:Int)*(b+a+k-1)
def priceS (w k:Nat) (b:Int) := ((k:Int)+1)*b+w
def threshold (a k:Nat) : Int:= ((k:Int)-1)*(a+k-2:Int)

def Value (w:Nat) (T:List Int) (f:Cell→Int) (val:Int) :=
  (∃g:Net,Solves g T ∧ Fits g w ∧ total f g=val) ∧
    ∀g:Net, Solves g T→Fits g w→val≤total f g

def CostCase (a k n w:Nat) :=
  ∀{g:Net},Solves g (targets a k)→Fits g w→(1::labels g).Nodup→g.length=k+1→
      ((k:Int)+1)*(n+1)+w≤total (units n) g

theorem crossing (hw:w+2=a+2*k) (b:Int) :
    priceK a k b-priceS w k b=threshold a k-b:=by
  have h:(w:Int)+2=(a:Int)+2*k:=by omega
  unfold priceK priceS threshold
  grind

theorem prices (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (two:2≤n) (b:Int) :
    total (tariff n b) (short a k)=priceK a k b ∧
    total (tariff n b) (long a k)=priceS w k b:=by
  obtain ⟨s,l⟩:=both v.large (Nat.le_of_eq hw.symm)
  have cost:=long_cost two v.large (k-1)
  rw [show k-1+1=k by omega] at cost
  rw [total_tariff,total_tariff,short_cost two v.large,cost,s.2.2,l.2.2,priceK,priceS,
    baseline,improved,Int.natCast_succ]
  have h:(w:Int)+2=(a:Int)+2*k:=by omega
  constructor <;> grind

theorem split_bill (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (two:2≤n) (hn:w≤n)
    (hb:(w:Int)≤b) (one:CostCase a k n w)
    (sol:Solves g (targets a k)) (fit:Fits g w) (nd:(1::labels g).Nodup) :
    (g.length=k ∧ total (tariff n b) g=priceK a k b) ∨
    (g.length=k+1 ∧ priceS w k b≤total (tariff n b) g) ∨
    (k+2≤g.length ∧ ((k:Int)+2)*b≤total (tariff n b) g):=by
  by_cases s:g.length≤k
  · exact .inl ⟨Nat.le_antisymm s (least v sol),
      (total_perm (f:=tariff n b) (perm_short v sol s)).trans (prices v hk hw two b).1⟩
  by_cases t:g.length=k+1
  · refine .inr (.inl ⟨t,?_⟩)
    have cost:=one sol fit nd t
    rw [total_tariff,t,Int.natCast_succ,priceS]
    grind
  exact .inr (.inr ⟨by omega,Many.lower v two hn hb sol fit nd (by omega)⟩)

theorem conditional (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (two:2≤n) (hn:w≤n)
    (hb:(w:Int)≤b) (one:CostCase a k n w) :
    Value w (targets a k) (tariff n b) (min (priceK a k b) (priceS w k b)):=by
  obtain ⟨s,l⟩:=both v.large (Nat.le_of_eq hw.symm)
  obtain ⟨ps,pl⟩:=prices v hk hw two b
  constructor
  · rcases Int.le_total (priceK a k b) (priceS w k b) with h|h
    · exact ⟨_,s.1,s.2.1,by omega⟩
    exact ⟨_,l.1,l.2.1,by omega⟩
  intro g sol fit
  obtain ⟨t,ok,ft,nd,sub,low⟩:=prune two hn hb sol.1 fit
  have st:Solves t (targets a k):=⟨ok,fun _ h=>sub (sol.2 h)⟩
  rcases split_bill v hk hw two hn hb one st ft nd with h|h|h
  · omega
  · omega
  have:priceS w k b≤((k:Int)+2)*b:=by
    rw [priceS,Int.add_mul,Int.one_mul,Int.add_mul];omega
  omega

theorem Value.certify {v:Int} (r:Value w T f v) :
    (∃g,Best w T f g) ∧ ∀g,Best w T f g→total f g=v:=by
  obtain ⟨⟨g,o,p,e⟩,low⟩:=r
  exact ⟨⟨g,o,p,fun t a b=>e.symm ▸ low t a b⟩,fun l s=>by
    have:=s.2.2 g o p
    have:=low l s.1 s.2.1
    omega⟩

#print axioms conditional
#print axioms Value.certify
end WordBits
