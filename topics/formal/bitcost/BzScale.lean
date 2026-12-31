import BzBase

/- Cost stabilization can start below the maximum coefficient length.
   For Lowpass 15 the exact threshold for all stored labels is five. -/
namespace WordBits.Lowpass
set_option maxHeartbeats 1600000
variable {T S:List Int} {x:Int} {c:Cell} {n:Nat}

def ready (x:Int) : Bool :=
  decide (0<x ∧ x%2=1 ∧ x≤2^(span x) ∧
    2^(5+span x-1)<M 5*x ∧ M 5*x<2^(5+span x))

theorem grows (posx:0<x) (hi:x≤2^(span x)) (hn:5≤n) (g:Range n x (n+span x)) :
    Range (n+1) x (n+1+span x):=by
  obtain ⟨lo,_⟩:=g
  constructor
  · have e:M (n+1)*x=2*(M n*x)+x:=by rw [M,M,Int.pow_succ];grind
    rw [e,show n+1+span x-1=(n+span x-1)+1 by omega,Int.pow_succ]
    omega
  rw [M,Int.sub_mul,Int.one_mul,Int.pow_add (a:=2) (m:=n+1)]
  have:=Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt (pos (n+1)))
  omega

theorem range_ready (h:ready x=true) (hn:5≤n) : Range n x (n+span x):=by
  unfold ready at h
  obtain ⟨p,_,hi,lo,b⟩:=of_decide_eq_true h
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero=>exact ⟨lo,b⟩
  | succ j ih=>exact grows (n:=5+j) p hi (Nat.le_add_right 5 j) ih

theorem scale (h:ready x=true) (hn:5≤n) : msb n x=n+span x:=
  exact_msb (range_ready h hn) (by omega)

def normalGain (c:Cell) : Nat := if c.op=.minusR then 0 else c.p

def normalCarry (c:Cell) : Int :=
  if span c.x+c.p<span c.z+c.r ∧ span c.y<span c.z+c.r then 1 else 0

def offset (c:Cell) : Int := (span c.z:Int)-normalGain c-normalCarry c

def safe (c:Cell) : Bool := decide (c.p≤4+span c.y ∧ normalGain c≤4+span c.z)

theorem delta_exact (hn:5≤n) (a:ready c.x=true) (b:ready c.y=true) (d:ready c.z=true)
    (s:safe c=true) : delta n c=offset c:=by
  have eq:gain n c=normalGain c:=by
    unfold safe at s
    have h:= (of_decide_eq_true s).1
    have le:c.p≤msb n c.y:=by rw [scale b hn];omega
    cases op:c.op <;> simp [gain,normalGain,op,le]
  have ec:carry n c=normalCarry c:=by
    rw [carry,normalCarry,scale a hn,scale b hn,scale d hn]
    split <;> split <;> omega
  rw [delta,units,baseCost,offset,eq,ec,scale d hn]
  omega

def bound (q:Int→Int) (us:List Cut) (c:Cell) : Bool :=
  safe c && decide (q c.z+contributions us c≤offset c)

def Covers (T:List Int) (q:Int→Int) (us:List Cut) :=
  ∀c:Cell,c.ok→c.x∈1::T→c.y∈1::T→c.z∈T→c.z≠c.x→c.z≠c.y→bound q us c=true

theorem certify {B:Int} {f:Cell→Int} {l:Net}
    (q:Int→Int) (us:List Cut) (ok:Solves l T)
    (nd:(1::T).Nodup) (len:l.length≤T.length) (ac:us.all (active T)=true)
    (rdy:(1::T).all ready=true) (loc:Covers T q us)
    (hn:5≤n) (cost:AddRight n B f) :
    l.length=T.length ∧ (T.length:Int)*B+(T.map q).sum+demand us≤total f l:=by
  apply certificate q us ok nd len ac
  intro c valid a b d nx ny
  obtain ⟨s,h⟩:=Bool.and_eq_true_iff.mp (loc c valid a b d nx ny)
  have le:=of_decide_eq_true h
  have r:=List.all_eq_true.mp rdy
  have price:=cost.1 c
  rw [tariff,delta_exact hn (r _ a) (r _ b) (r _ (List.mem_cons_of_mem _ d)) s] at price
  omega

#print axioms certify
end WordBits.Lowpass
