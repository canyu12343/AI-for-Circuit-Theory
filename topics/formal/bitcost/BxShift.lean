import BxOpt

namespace WordBits
set_option maxHeartbeats 1800000
variable {a k n w:Nat} {g l:Net} {b:Int} {T:List Int} {f:Cell→Int}

/-- Right shifts may cost extra. Their expense need not be specified more closely. -/
def AddRight (n:Nat) (b:Int) (f:Cell→Int) :=
  (∀c,tariff n b c≤f c) ∧ (∀c,c.r=0→f c=tariff n b c)

theorem base_charge (n:Nat) (b:Int) : AddRight n b (tariff n b) :=
  ⟨fun _=>Int.le_refl _,fun _ _=>rfl⟩

theorem raise_price (p:AddRight n b f) (l:Net) : total (tariff n b) l≤total f l:=by
  induction l with
  | nil=>exact Int.le_refl _
  | cons c t ih=>rw [total_cons,total_cons];exact Int.add_le_add (p.1 _) ih

theorem fixed_price (p:AddRight n b f) (a k:Nat) :
    total f (short a k)=total (tariff n b) (short a k) ∧
    total f (long a k)=total (tariff n b) (long a k):=by
  constructor
  · induction k with
    | zero=>rfl
    | succ j ih=>rw [short,total_cons,total_cons,p.2 _ rfl,ih]
  induction k with
  | zero=>simp only [long,total_cons,p.2 helper rfl];rfl
  | succ j ih=>
    cases j with
    | zero=>
      rw [long,total_cons,total_cons,p.2 _ rfl]
      exact congrArg (_+·) ih
    | succ j=>rw [long,total_cons,total_cons,p.2 _ rfl,ih]

theorem premium (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (two:2≤n) (hn:w≤n)
    (hb:(w:Int)≤b) (one:CostCase a k n w) (p:AddRight n b f) :
    Value w (targets a k) f (min (priceK a k b) (priceS w k b)):=by
  obtain ⟨s,l⟩:=both v.large (Nat.le_of_eq hw.symm)
  obtain ⟨ps,pl⟩:=prices v hk hw two b
  obtain ⟨fs,fl⟩:=fixed_price p a k
  constructor
  · rcases Int.le_total (priceK a k b) (priceS w k b) with h|h
    · exact ⟨_,s.1,s.2.1,by omega⟩
    exact ⟨_,l.1,l.2.1,by omega⟩
  exact fun t o ft=>Int.le_trans ((conditional v hk hw two hn hb one).2 t o ft) (raise_price p t)

theorem choices (v:Valid a k) (hk:1≤k) (hw:w+2=a+2*k) (two:2≤n) (hn:w≤n)
    (hb:(w:Int)≤b) (one:CostCase a k n w) (p:AddRight n b f) :
    (Best w (targets a k) f (short a k) ↔ threshold a k≤b) ∧
    (Best w (targets a k) f (long a k) ↔ b≤threshold a k) ∧
    ((∃g,Best w (targets a k) f g ∧ g.length≤k) ↔ threshold a k≤b):=by
  obtain ⟨s,l⟩:=both v.large (Nat.le_of_eq hw.symm)
  obtain ⟨ps,pl⟩:=prices v hk hw two b
  obtain ⟨fs,fl⟩:=fixed_price p a k
  have sol:=premium v hk hw two hn hb one p
  have:=crossing hw b
  have sh:Best w (targets a k) f (short a k) ↔ threshold a k≤b:=by
    constructor
    · intro h
      have:=h.2.2 _ l.1 l.2.1
      omega
    intro low
    exact ⟨s.1,s.2.1,fun x o fit=>by have:=sol.2 x o fit;omega⟩
  refine ⟨sh,⟨?_,?_⟩,⟨?_,fun h=>⟨_,sh.mpr h,Nat.le_of_eq s.2.2⟩⟩⟩
  · intro h
    have:=h.2.2 _ s.1 s.2.1
    omega
  · intro high
    exact ⟨l.1,l.2.1,fun x o fit=>by have:=sol.2 x o fit;omega⟩
  rintro ⟨g,h,len⟩
  have:=total_perm (f:=f) (perm_short v h.1 len)
  have:=h.2.2 _ l.1 l.2.1
  omega

#print axioms premium
#print axioms choices
end WordBits
