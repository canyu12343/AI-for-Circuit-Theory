import BiOutcome
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {u:Int→Nat} {n:Nat}

/-- The scale need only be exact on the root and target labels.
    On a high label a logarithmic lower estimate suffices. -/
structure Scale (n:Nat) (u:Int→Nat):Prop where
  poolEq:∀x∈pool,u x=n+span x
  high:∀h:Int,2048≤h→∀j:Nat,(2:Int)^j≤h→n+j≤u h

theorem high_msb (hn:2≤n) (ph:0<h) (step:(2:Int)^j≤h) :
    n+j≤msb n h:=by
  have p:=(root_range hn).1
  rw [Int.mul_one] at p
  have a:=Int.mul_lt_mul_of_pos_right p ph
  have g:=Int.mul_le_mul_of_nonneg_left step (Int.le_of_lt (pos (n-1)))
  rw [←Int.pow_add] at g
  have low:(2:Int)^(n-1+j)<M n*h:=Int.lt_of_le_of_lt g a
  have t:=pos (n-1+j)
  have cast:((2^(n-1+j):Nat):Int)=2^(n-1+j):=by simp
  have le:n-1+j≤((M n*h).toNat).log2:=(Nat.le_log2 (by omega)).mpr (by omega)
  rw [msb];omega

theorem msb_scale (hn:5≤n) : Scale n (msb n):=by
  refine ⟨fun x m=>scale (List.all_eq_true.mp widths25 _ m) hn,?_⟩
  intro h p j le
  exact high_msb (by omega) (by omega) le

theorem span_scale : Scale 0 span:=by
  refine ⟨fun _ _=>(Nat.zero_add _).symm,?_⟩
  intro h p j le
  have cast:((2^j:Nat):Int)=(2:Int)^j:=by simp
  have a:j≤h.toNat.log2:=(Nat.le_log2 (by omega)).mpr (by omega)
  rw [span,ite_eq_right (show h≠1 by omega)]
  omega

def metric (n:Nat) (u:Int→Nat) (b:Int) (c:Cell):Int :=
  b+u c.z-n-normalGain c-
    (if u c.x+c.p<u c.z+c.r ∧ u c.y<u c.z+c.r then 1 else 0)

def Formula (n:Nat) (u:Int→Nat) (b:Int) (f:Cell→Int) (l:Net) :=
  ∀c∈l,metric n u b c≤f c ∨
    (c.op=.plus ∧ 0<c.p ∧ b+u c.y≤(c.p:Int)+n ∧ 0≤f c)

theorem regular_high (s:Scale n u) (hi:2048≤a.z)
    (q:metric n u b a≤f a) : Regular b a (f a):=by
  intro j lower
  have:=s.high _ hi j lower
  rw [metric] at q;split at q <;>omega

theorem Scale.rates (s:Scale n u) (lo:8≤b) (q:Formula n u b f l) :
    Rates b f l:=by
  refine ⟨lo,?_,?_,?_⟩
  · intro c m x y z k
    have sy:=s.poolEq _ y
    rcases q _ m with reg|⟨_,_,p,_⟩
    · rw [metric,s.poolEq _ x,sy,s.poolEq _ (target z)] at reg
      rw [offset,normalCarry];split <;>split at reg <;>omega
    have:=(of_decide_eq_true k).1
    omega
  · intro a m h _ y
    rcases q _ m with reg|⟨op,_,p,t⟩
    · exact .inl (regular_high s h reg)
    have:=s.poolEq _ y
    exact .inr ⟨op,by omega,t⟩
  intro a _ h c m r
  have z:=s.poolEq _ (target r.z)
  rcases q _ m with reg|⟨op,p,_⟩
  · rw [metric,z] at reg
    rw [OrdinaryRead]
    rcases r.block with ⟨_,eq,w,_,branch⟩|⟨p,_,_⟩
    · rcases branch with ⟨op,_⟩|⟨op,_⟩
      · have uh:=s.high _ h 11 (by omega)
        have sz:=(small (target r.z)).2.2.2
        rw [normalGain,ite_eq_right (show c.op≠.minusR by rw [op];decide),w,
          ite_eq_right (by omega)] at reg
        rw [ite_eq_left ⟨op,eq⟩];omega
      rw [normalGain,ite_eq_left op] at reg
      rw [ite_eq_right (by grind)];split at reg <;>omega
    rw [normalGain,p] at reg
    simp only [ite_self] at reg
    split <;> split at reg <;>omega
  rcases r.block with ⟨_,_,_,_,⟨o,_⟩|⟨o,_⟩⟩|⟨p0,_,_⟩ <;>grind

theorem all_regular (s:Scale n u) (lo:8≤b) (cl:Legal l)
    (normal:∀c∈l,metric n u b c≤f c) :
    Rates b f l ∧ Reserve b (b-1) f l:=by
  refine ⟨s.rates lo (fun _ m=>.inl (normal _ m)),?_⟩
  intro a m high x y disc
  have regular:=regular_high s high (normal _ m)
  have eq:a.ok:=by
    clear normal
    induction cl with
    | base=>exact (List.not_mem_nil m).elim
    | step _ _ _ ok ih=>
      rcases List.mem_cons.mp m with rfl|m
      · exact ok
      exact ih m
  have p:=eq.1
  have r:a.r=0:=by
    have h:=disc.2.1
    omega
  have id:=eq.2.2.2
  rw [disc.1,Op.apply,r,Int.pow_zero,Int.one_mul] at id
  have ex:=Int.mul_le_mul_of_nonneg_left (small x).1 (Int.le_of_lt (pos a.p))
  have ey:=(small y).1
  have highfee:=regular a.p (by omega)
  simp [normalGain,disc.1] at highfee
  omega

end LP.Wide
