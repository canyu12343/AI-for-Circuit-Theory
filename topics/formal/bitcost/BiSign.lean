import BiOvershoot
import BiPorts

namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {n:Nat} {u:Int→Nat}

theorem max_gain (g:Clean c) : normalGain c≤10:=by
  rw [normalGain]
  split
  · omega
  next ne=>
    apply Nat.le_of_not_gt
    intro bad
    have hi:=WordBits.up (show 11≤c.p by omega)
    have lo:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
    have gy:=g.right
    have gz:=g.out
    unfold Good at gy gz
    have a:=g.ok.1
    have eq:=g.ok.2.2.2
    rw [show c.r=0 by omega,Int.pow_zero,Int.one_mul] at eq
    cases op:c.op <;>rw [op,Op.apply] at eq <;> first | contradiction | omega

theorem outlier_rate (o:Outlier l a) (r:Rates b f l) (m:c∈l) :
    min 0 (b-9)≤f c:=by
  obtain ⟨ok,x,y,z,nx,ny⟩:=inputs o.ok o.distinct m
  have b8:=r.low
  by_cases eq:c.z=a.z
  · have same:=o.unique m eq
    subst c
    rcases r.high a o.mem o.high o.up.x o.up.y with ordinary|free
    · have:=o.up.base o.high ordinary;omega
    have:=free.2.2;omega
  by_cases use:reads a.z c
  · have rd:=o.read m use
    have high:=r.use a o.mem o.high c m rd
    rw [OrdinaryRead] at high
    split at high
    · next h=>
      have:=read_limit o.up rd h.1 h.2;omega
    omega
  have sx:=o.inPool x (fun e=>use (.inl e))
  have sy:=o.inPool y (fun e=>use (.inr e))
  have sz:=o.label z eq
  have k:=(old_price ok sx sy sz nx ny).1
  have:= (of_decide_eq_true k).2
  have low:=r.inPool c m sx sy sz k
  rw [offset,normalCarry] at low
  split at low <;>omega

theorem weak_floor (s:Feasible26 l) (scale:Scale n u) (lo:8≤b)
    (reg:Formula n u b f l)
    (nz:∀c:Cell,Clean c→n+2≤u c.z) (m:c∈l) :
    min 0 (b-9)≤f c:=by
  rcases s.split with fit|⟨a,o⟩
  · rcases reg _ m with step|alt
    · have u:=all_clean s.1.1 fit s.2.1 _ m
      have:=nz _ u
      have:=max_gain u
      rw [metric] at step
      split at step <;>omega
    have:=alt.2.2.2;omega
  exact outlier_rate o (scale.rates lo reg) m

theorem three_low (h:8≤n) (c:Cell) (s:Clean c) : n+2≤msb n c.z:=by
  have p:=s.out
  unfold Good at p
  have e:=s.notroot
  have g:3≤c.z:=by omega
  have a:=(prod_range (n:=n) (i:=2) (by omega) (by decide)).1
  rw [show M 2=3 by decide] at a
  have m:=large (show 2≤n by omega)
  have:=Int.mul_le_mul_of_nonneg_left g (show 0≤M n by omega)
  have t:=cap n c.z
  apply Nat.le_of_not_gt
  intro bad
  have:=WordBits.up (show msb n c.z≤n+2-1 by omega)
  omega

theorem manuscript_floor (h:8≤n) (g:AddRight n ((n:Int)+1) f)
    (s:Feasible26 l) (m:c∈l) : 0≤f c:=by
  have v:=weak_floor s (msb_scale (n:=n) (by omega)) (show 8≤(n:Int)+1 by omega)
    (manuscript_raw h (by omega) (by omega) g s).1 (three_low h) m
  omega

theorem shifted_floor (h:8≤n) (g:AddRight n n f)
    (s:Feasible26 l) (m:c∈l) : min 0 ((n:Int)-9)≤f c:=
  weak_floor s (msb_scale (n:=n) (by omega)) (by omega)
    (manuscript_raw h (by omega) (by omega) g s).1 (three_low h) m

theorem appendix_floor (h:8≤n) (g:AppendixRight n f)
    (s:Feasible26 l) (m:c∈l) : min 0 ((n:Int)-9)≤f c:=
  weak_floor s (msb_scale (n:=n) (by omega)) (by omega)
    (appendix_raw h g l).1 (three_low h) m

theorem signed_floor (h:8≤n) (s:Feasible26 l) (m:c∈l) :
    min 0 ((n:Int)-9)≤signedCharge n c:=by
  refine weak_floor s span_scale (by omega)
    (fun t _=>.inl (signed_metric n t)) ?_ m
  intro t q
  have:=q.out.1
  have:=q.notroot
  have:=(q.out.range (by omega)).2.2.1
  omega

#print axioms manuscript_floor
#print axioms signed_floor
end LP.Wide
