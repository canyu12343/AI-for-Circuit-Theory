import McExact

/- First quartic of atlas4. H below is the positive first output,
   opposite to the letter H in the source identity. All intermediates
   here are positive odd integers in the original symmetric Gate model. -/
namespace FiniteShift.Quartic
open Gap FreeCut
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

variable {N t : Nat} {x y : Int}

def H (y : Int) := 2*y-1
def J (y : Int) := 15+2*y
def K (y : Int) := 11+2*y
def T (y : Int) := (3-2*y)*(K y^2-4*y*H y^2)
def bank (y : Int) := [K y,J y,H y]
def targets (y : Int) := T y::bank y

theorem series (y : Int) : T y=363-122*y-20*y^2-88*y^3+32*y^4 := by
  unfold T K H
  grind

theorem order (h : 4≤y) : 1<H y ∧ H y<K y ∧ K y<J y ∧ J y<T y := by
  have a:=ParitySeven.mono h (show 1<2 by decide)
  have b:=ParitySeven.mono h (show 2<3 by decide)
  have c:=ParitySeven.mono h (show 3<4 by decide)
  rw [Int.pow_one] at a
  rw [series]
  unfold H K J
  omega

theorem distinct (h : 4≤y) : (1::targets y).Nodup := by
  obtain ⟨a,b,c,d⟩:=order h
  simp only [targets,bank,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,not_or]
  repeat' first | assumption | constructor | omega | simp

theorem gate {a b z : Int} {l : V} {j : Nat} (c : Circuit l)
    (ma : a∈1::l) (mb : b∈1::l) (hj : 1≤j)
    (eq : z=2^j*a+b ∨ z=2^j*a-b ∨ z=b-2^j*a) (pos : 0<z) :
    Circuit (z::l) := by
  exact ParitySeven.step c ma mb (show 1≤1 by decide)
    (show (2:Int)=2^(1:Nat) by rfl) hj (by omega) pos

theorem shift (d : Nat) (hy : y=(2:Int)^N) :
    (2:Int)^(N+d)=2^d*y := by rw [hy,Int.pow_add,Int.mul_comm]

theorem bankOK (h : 2≤N) (hy : y=(2:Int)^N) : Circuit (bank y) := by
  have m:4≤y:=by rw [hy];exact two_mono h
  unfold bank
  refine gate (a:=1) (b:=J y) ?_ (by simp) (by simp) (show 1≤2 by decide)
    (.inr (.inr ?_)) ?_
  · refine gate (a:=1) (b:=H y) ?_ (by simp) (by simp) (show 1≤4 by decide)
      (.inl ?_) ?_
    · refine gate (a:=1) (b:=1) .root (by simp) (by simp) (show 1≤N+1 by omega)
        (.inr (.inl ?_)) ?_
      · rw [shift 1 hy,Int.pow_one,Int.mul_one];rfl
      unfold H;omega
    · unfold J H;grind
    unfold J;omega
  · unfold K J;grind
  unfold K;omega

/-- The all-index upper bound uses U with reversed sign, W divided
    by four, and Q,D with reversed sign. -/
def U (y : Int) := 4*y*H y-K y
def V1 (y : Int) := 2*y*U y-U y
def W (y : Int) := 3*K y
def Q (y : Int) := V1 y-4*W y
def D (y : Int) := 3*Q y
def six (y : Int) := T y::D y::Q y::W y::V1 y::U y::bank y

theorem six_eq (y : Int) : T y=2*y*Q y-D y := by
  unfold T D Q W V1 U H K
  grind

theorem six_positive (h : 4≤y) :
    0<U y ∧ 0<V1 y ∧ 0<W y ∧ 0<Q y ∧ 0<D y ∧ 0<T y := by
  have a:=ParitySeven.mono h (show 1<2 by decide)
  have b:=ParitySeven.mono h (show 2<3 by decide)
  rw [Int.pow_one] at a
  have u : U y=8*y^2-6*y-11 := by unfold U H K;grind
  have q : Q y=16*y^3-20*y^2-40*y-121 := by unfold Q V1 U W H K;grind
  have v : V1 y=Q y+4*W y := by unfold Q;omega
  obtain ⟨j,l,f,t⟩:=order h
  unfold D
  rw [v,q,u]
  unfold W
  omega

theorem sixOK (h : 2≤N) (hy : y=(2:Int)^N) : Circuit (six y) := by
  have m:4≤y:=by rw [hy];exact two_mono h
  obtain ⟨pu,pv,pw,pq,pd,pt⟩:=six_positive m
  unfold six
  refine gate (a:=Q y) (b:=D y) ?_ (by simp) (by simp) (show 1≤N+1 by omega)
    (.inr (.inl (by rw [shift 1 hy,Int.pow_one,six_eq]))) pt
  refine gate (a:=Q y) (b:=Q y) ?_ (by simp) (by simp) (show 1≤1 by decide)
    (.inl (by unfold D;grind)) pd
  refine gate (a:=W y) (b:=V1 y) ?_ (by simp) (by simp) (show 1≤2 by decide)
    (.inr (.inr rfl)) pq
  refine gate (a:=K y) (b:=K y) ?_ (by simp [bank]) (by simp [bank]) (show 1≤1 by decide)
    (.inl (by unfold W;grind)) pw
  refine gate (a:=U y) (b:=U y) ?_ (by simp) (by simp) (show 1≤N+1 by omega)
    (.inr (.inl (by rw [shift 1 hy,Int.pow_one];rfl))) pv
  exact gate (a:=H y) (b:=K y) (bankOK h hy) (by simp [bank]) (by simp [bank])
    (show 1≤N+2 by omega) (.inr (.inl (by rw [shift 2 hy];rfl))) pu


/-- At even N=2t use the odd half of the second intermediate. -/
def F (x : Int) := 2*x*H (x^2)+K (x^2)
def G (x : Int) (t : Nat) := 2^(3*t-1)*F x-F x
def L (x : Int) (t : Nat) := 8*x*G x t-F x
def M (x : Int) (t : Nat) := 2*x*L x t-L x t
def five (x : Int) (t : Nat) := T (x^2)::M x t::L x t::G x t::F x::bank (x^2)

theorem double_G (h : 1≤t) (hx : x=(2:Int)^t) :
    2*G x t=x^3*F x-2*F x := by
  have p : (2:Int)*2^(3*t-1)=x^3 := by
    rw [Int.mul_comm,←Int.pow_succ,show (3*t-1).succ=t*3 by omega,Int.pow_mul,hx]
  unfold G
  rw [Int.mul_sub,←Int.mul_assoc,p]

theorem five_eq (h : 1≤t) (hx : x=(2:Int)^t) :
    T (x^2)=M x t-32*G x t := by
  have a : M x t-32*G x t=(8*x^2-4*x-16)*(2*G x t)-(2*x-1)*F x := by
    unfold M L
    grind
  rw [a,double_G h hx]
  unfold T F H K
  grind

theorem five_positive (h : 1≤t) (hx : x=(2:Int)^t) :
    0<F x ∧ 0<G x t ∧ 0<L x t ∧ 0<M x t ∧ 0<T (x^2) := by
  have p : 2≤x:=by rw [hx];exact two_mono h
  have q : 4≤x^2 := by
    rw [hx,←Int.pow_mul]
    exact two_mono (show 2≤t*2 by omega)
  obtain ⟨a,b,c,d⟩:=order q
  have f : 0<F x := by
    have := Int.mul_pos (show 0<2*x by omega) (show 0<H (x^2) by omega)
    unfold F
    omega
  have g : F x≤G x t := by
    have z : 2≤(2:Int)^(3*t-1) := two_mono (show 1≤3*t-1 by omega)
    have := Int.mul_le_mul_of_nonneg_right z (Int.le_of_lt f)
    unfold G
    omega
  have l : 0<L x t := by
    have := Int.mul_le_mul_of_nonneg_right (show 2≤8*x by omega) (show 0≤G x t by omega)
    unfold L
    omega
  have m :=Int.mul_le_mul_of_nonneg_right (show 2≤2*x by omega) (Int.le_of_lt l)
  unfold M
  omega

theorem fiveOK (h : 1≤t) (hx : x=(2:Int)^t) : Circuit (five x t) := by
  have banked : Circuit (bank (x^2)) :=
    bankOK (show 2≤t*2 by omega) (by rw [hx,Int.pow_mul])
  obtain ⟨pf,pg,pl,pm,pt⟩:=five_positive h hx
  unfold five
  refine gate (a:=G x t) (b:=M x t) ?_ (by simp) (by simp) (show 1≤5 by decide)
    (.inr (.inr (five_eq h hx))) pt
  refine gate (a:=L x t) (b:=L x t) ?_ (by simp) (by simp) (show 1≤t+1 by omega)
    (.inr (.inl (by rw [shift 1 hx,Int.pow_one];rfl))) pm
  refine gate (a:=G x t) (b:=F x) ?_ (by simp) (by simp) (show 1≤t+3 by omega)
    (.inr (.inl (by rw [shift 3 hx];rfl))) pl
  refine gate (a:=F x) (b:=F x) ?_ (by simp) (by simp) (show 1≤3*t-1 by omega)
    (.inr (.inl rfl)) pg
  exact gate (a:=H (x^2)) (b:=K (x^2)) banked (by simp [bank]) (by simp [bank])
    (show 1≤t+1 by omega) (.inl (by rw [shift 1 hx,Int.pow_one];rfl)) pf

def budget (N : Nat) := if N%2=0 then 8 else 9

theorem upper (h : 2≤N) : Cost (targets (2^N)) (budget N) := by
  unfold budget
  split
  next e =>
    let t:=N/2
    have t1:1≤t:=by unfold t;omega
    have hx : (2:Int)^N=((2:Int)^t)^2 := by
      rw [←Int.pow_mul,show t*2=N by unfold t;omega]
    rw [hx]
    refine ⟨_,fiveOK t1 rfl,?_,Nat.le_refl _⟩
    intro z m
    simp only [targets,five,List.mem_cons] at *
    grind only
  next =>
    refine ⟨_,sixOK h rfl,?_,Nat.le_refl _⟩
    intro z m
    simp only [targets,six,List.mem_cons] at *
    grind only

#print axioms distinct
#print axioms sixOK
#print axioms fiveOK
#print axioms upper
end FiniteShift.Quartic
