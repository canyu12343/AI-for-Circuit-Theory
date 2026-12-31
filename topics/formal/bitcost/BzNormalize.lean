import BzScale
/- All legal normalized cells with fixed labels can be checked via pairs.
   Factor the positive sum or difference of two unshifted labels.
   No a priori shift cap is assumed for the excluded networks. -/
namespace WordBits.Lowpass
set_option maxHeartbeats 1800000
variable {j h:Nat} {x y z u v:Int}

def strip : Nat→Int→Nat×Int
  | 0,x=>(0,x)
  | h+1,x=>if x%2=1 then (0,x) else
      let e:=strip h (x/2)
      (e.1+1,e.2)

theorem strip_odd (j:Nat) (o:x%2=1) : strip j x=(0,x):=by
  cases j with
  | zero=>rfl
  | succ k=>rw [strip,ite_eq_left o]

theorem decompose (o:x%2=1) (b:j≤h) : strip h (2^j*x)=(j,x):=by
  induction j generalizing h with
  | zero=>rw [Int.pow_zero,Int.one_mul];exact strip_odd _ o
  | succ j ih=>
    cases h with
    | zero=>omega
    | succ h=>
      have e:(2:Int)^(j+1)*x=2*(2^j*x):=by rw [Int.pow_succ];grind
      have even:(2*(2^j*x))%2≠1:=by omega
      rw [e,strip,ite_eq_right even,Int.mul_ediv_cancel_left _ (by decide: (2:Int)≠0),
        ih (by omega)]

theorem strip_rule (ox:x%2=1) (px:0<x) (eq:y=2^j*x)
    (small:y<2^12) : 0<y ∧ strip 11 y=(j,x):=by
  rw [eq] at small ⊢
  refine ⟨Int.mul_pos (pos j) px,decompose ox ?_⟩
  by_cases b:j≤11
  · exact b
  have high:=up (show 12≤j by omega)
  have:=Int.mul_le_mul_of_nonneg_left (show 1≤x by omega) (Int.le_of_lt (pos j))
  omega

def guardCell (test:Cell→Bool) (c:Cell) : Bool :=
  if c.z=1 ∨ c.z=c.x ∨ c.z=c.y then true else test c

def sumTest (pool:List Int) (test:Cell→Bool) (u v:Int) : Bool :=
  let e:=strip 11 (u+v)
  if e.2∈pool then
    guardCell test ⟨u,v,0,e.1,.plus,e.2⟩ &&
    guardCell test ⟨e.2,v,e.1,0,.minusR,u⟩
  else true

def diffTest (pool:List Int) (test:Cell→Bool) (u v:Int) : Bool :=
  if 0<u-v then
    let e:=strip 11 (u-v)
    if e.2∈pool then
      guardCell test ⟨u,v,0,e.1,.minusR,e.2⟩ &&
      guardCell test ⟨v,u,0,e.1,.minusL,e.2⟩ &&
      guardCell test ⟨e.2,v,e.1,0,.plus,u⟩ &&
      guardCell test ⟨e.2,u,e.1,0,.minusL,v⟩
    else true
  else true

def rowTest (pool:List Int) (test:Cell→Bool) (u:Int) : Bool :=
  pool.all (fun v=>sumTest pool test u v && diffTest pool test u v)

def inRange (x:Int) : Bool := decide (0<x ∧ x%2=1 ∧ x<2^11)

structure Exhaust (pool:List Int) (test:Cell→Bool) : Prop where
  valid:pool.all inRange=true
  rows:pool.all (rowTest pool test)=true

variable {P:List Int} {test:Cell→Bool}

theorem Exhaust.label (a:Exhaust P test) (h:x∈P) : 0<x ∧ x%2=1 ∧ x<2^11:=
  of_decide_eq_true (List.all_eq_true.mp a.valid _ h)

theorem Exhaust.pair (a:Exhaust P test) (hu:u∈P) (hv:v∈P) :
    sumTest P test u v=true ∧ diffTest P test u v=true:=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp a.rows _ hu) _ hv)

theorem Exhaust.sum (a:Exhaust P test) (hu:u∈P) (hv:v∈P) (hx:x∈P)
    (eq:u+v=2^j*x) :
    guardCell test ⟨u,v,0,j,.plus,x⟩=true ∧
    guardCell test ⟨x,v,j,0,.minusR,u⟩=true:=by
  have h:=(a.pair hu hv).1
  have m:=a.label hu
  have n:=a.label hv
  have g:=a.label hx
  have s:=strip_rule g.2.1 g.1 eq (by omega)
  simp only [sumTest,s.2,hx,ite_true,Bool.and_eq_true] at h
  exact h

theorem Exhaust.diff (a:Exhaust P test) (hu:u∈P) (hv:v∈P) (hx:x∈P)
    (eq:u-v=2^j*x) :
    guardCell test ⟨u,v,0,j,.minusR,x⟩=true ∧
    guardCell test ⟨v,u,0,j,.minusL,x⟩=true ∧
    guardCell test ⟨x,v,j,0,.plus,u⟩=true ∧
    guardCell test ⟨x,u,j,0,.minusL,v⟩=true:=by
  have h:=(a.pair hu hv).2
  have m:=a.label hu
  have n:=a.label hv
  have g:=a.label hx
  have s:=strip_rule g.2.1 g.1 eq (by omega)
  simp only [diffTest,s.1,s.2,hx,ite_true,Bool.and_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem Exhaust.covers (a:Exhaust P test) (c:Cell) (ok:c.ok)
    (hx:c.x∈P) (hy:c.y∈P) (hz:c.z∈P) (nr:c.z≠1) (nx:c.z≠c.x) (ny:c.z≠c.y) :
    test c=true:=by
  have eq:guardCell test c=test c:=by simp [guardCell,nr,nx,ny]
  rw [←eq]
  rcases c with ⟨x,y,p,r,op,z⟩
  change x∈P at hx
  change y∈P at hy
  change z∈P at hz
  simp only [Cell.ok] at ok
  rcases ok with ⟨⟨_,rfl⟩|⟨rfl,_⟩,_,_,e⟩
  · simp only [Int.pow_zero,Int.one_mul] at e
    cases op <;> simp only [Op.apply] at e
    · exact (a.diff hz hy hx (j:=p) (by omega)).2.2.1
    · exact (a.sum hz hy hx (j:=p) (by omega)).2
    · exact (a.diff hy hz hx (j:=p) (by omega)).2.2.2
  simp only [Int.pow_zero,Int.one_mul] at e
  cases op <;> simp only [Op.apply] at e
  · exact (a.sum hx hy hz e).1
  · exact (a.diff hx hy hz e).1
  · exact (a.diff hy hx hz e).2.1

theorem complete {T:List Int} {q:Int→Int} {us:List Cut} (away:1∉T)
    (h:Exhaust (1::T) (bound q us)) : Covers T q us:=by
  intro c ok x y z nx ny
  exact h.covers c ok x y (List.mem_cons_of_mem _ z) (fun e=>away (e ▸ z)) nx ny

#print axioms complete
end WordBits.Lowpass
