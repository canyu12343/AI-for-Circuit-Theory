import BiScale
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {n:Nat}

theorem cap (n:Nat) (z:Int) : M n*z<2^(msb n z):=by
  have a:=Nat.lt_log2_self (n:=(M n*z).toNat)
  have cast:((2^(((M n*z).toNat).log2+1):Nat):Int)=2^(((M n*z).toNat).log2+1):=by simp
  rw [msb];omega

theorem cap_le (u:M n*z<2^k) (p:0<k) : msb n z≤k:=by
  have cast:((2^k:Nat):Int)=(2:Int)^k:=by simp
  rw [msb]
  by_cases h:(M n*z).toNat=0
  · rw [h,show (0:Nat).log2=0 by decide];omega
  have:=(Nat.log2_lt h).mpr (show (M n*z).toNat<2^k by omega)
  omega

theorem gap_carry (ok:c.ok) (op:c.op=.plus)
    (p:msb n c.y≤c.p) : carry n c=0:=by
  have mode:=ok.1
  have py:0<msb n c.y:=by rw [msb];omega
  have r:c.r=0:=by omega
  have base:=ok.2.2.2
  rw [op,Op.apply,r,Int.pow_zero,Int.one_mul] at base
  have prod:M n*c.z=2^c.p*(M n*c.x)+M n*c.y:=by
    rw [←base,Int.mul_add,←Int.mul_assoc,Int.mul_comm (M n) (2^c.p),Int.mul_assoc]
  have ax:=cap n c.x
  have ay:=Int.lt_of_lt_of_le (cap n c.y) (WordBits.up p)
  have q:=Int.mul_le_mul_of_nonneg_left
    (show M n*c.x+1≤2^(msb n c.x) by omega) (Int.le_of_lt (pos c.p))
  rw [Int.mul_add,Int.mul_one,←Int.pow_add] at q
  have v:=cap_le (n:=n) (z:=c.z) (k:=c.p+msb n c.x) (by omega) (by omega)
  rw [carry,ite_eq_right (by omega)]

theorem as_metric (n:Nat) (b:Int) (c:Cell) :
    metric n (msb n) b c=cutless n b c:=rfl

theorem manuscript_raw (h:8≤n) (lo:(n:Int)≤b) (hi:b≤(n:Int)+1)
    (g:AddRight n b f) (s:Feasible26 l) :
    Formula n (msb n) b f l ∧ Reserve b (b-n) f l:=by
  have reg {c:Cell} (test:c.op≠.plus ∨ c.p≤msb n c.y) : metric n (msb n) b c≤f c:=by
    rw [as_metric,←as_cutless test];exact g.1 c
  have free {c:Cell} (m:c∈l) (op:c.op=.plus) (p:msb n c.y<c.p) :
      b-n≤f c:=by
    have ck:=(inputs s.1.1 s.2.1 m).1
    have fee:=g.1 c
    have cc:=gap_carry ck op (Nat.le_of_lt p)
    rw [tariff,delta,units,baseCost,gain,op,ite_eq_right (by omega),cc] at fee
    dsimp only at fee
    omega
  constructor
  · intro c m
    by_cases ck:c.op≠.plus ∨ c.p≤msb n c.y
    · exact .inl (reg ck)
    have op:c.op=.plus:=by grind
    have p:msb n c.y<c.p:=Nat.lt_of_not_ge (fun e=>ck (.inr e))
    have:=free m op p
    exact .inr ⟨op,by omega,by omega,by omega⟩
  intro a m high x y disc
  by_cases nonover:msb n a.y<a.p
  · exact free m disc.1 nonover
  have regular:=regular_high (msb_scale (n:=n) (by omega)) high (reg (c:=a) (.inr (by omega)))
  have ok:=(inputs s.1.1 s.2.1 m).1
  have mode:=ok.1
  have:=disc.2.1
  have r:a.r=0:=by omega
  have op:=ok.2.2.2
  rw [disc.1,Op.apply,r,Int.pow_zero,Int.one_mul] at op
  have:=Int.mul_le_mul_of_nonneg_left (small x).1 (Int.le_of_lt (pos a.p))
  have:=(small y).1
  have fee:=regular a.p (by omega)
  simp [normalGain,disc.1] at fee
  omega

theorem manuscript_wide (h:8≤n) (g:AddRight n ((n:Int)+1) f) :
    Frontier ((n:Int)+1) f ∧ ∀l,Feasible26 l→Reserve ((n:Int)+1) 1 f l:=by
  have raw {t:Net} (s:Feasible26 t):=manuscript_raw h (by omega) (by omega) g s
  refine ⟨frontier (manuscript h g).toGlobal (fun t s=>
    (msb_scale (n:=n) (by omega)).rates (by omega) (raw s).1),?_⟩
  intro t s
  have reserve:=(raw s).2
  rw [show (n:Int)+1-n=1 by omega] at reserve
  exact reserve

theorem shifted_wide (h:8≤n) (g:AddRight n n f) : Frontier n f:=by
  exact frontier (shifted h g) (fun t s=>
    (msb_scale (n:=n) (by omega)).rates (by omega)
      (manuscript_raw h (by omega) (by omega) g s).1)

theorem paper_wide (h:8≤n) : Frontier ((n:Int)+1) (units n):=by
  rw [←as_units];exact (manuscript_wide h (base_charge _ _)).1

theorem index_wide (h:8≤n) : Frontier n (indexCost n):=by
  rw [←as_index];exact shifted_wide h (base_charge _ _)

theorem appendix_raw (h:8≤n) (g:AppendixRight n f) (l:Net) :
    Formula n (msb n) n f l ∧ Reserve n 1 f l:=by
  constructor
  · intro c _
    have fee:=g.1 c
    rw [appendix] at fee
    split at fee
    · next m=>
      have q:0<msb n c.y:=by unfold msb;omega
      exact .inr ⟨m.1,by omega,by omega,by omega⟩
    exact .inl fee
  intro a _ _ _ y d
  have sy:=(msb_scale (n:=n) (by omega)).poolEq _ y
  have p:=d.2.1
  have u:=g.1 a
  rw [appendix,ite_eq_left ⟨d.1,by omega⟩] at u
  exact u

theorem appendix_wide (h:8≤n) (g:AppendixRight n f) :
    Frontier n f ∧ ∀l,Reserve n 1 f l:=by
  exact ⟨frontier (zero_based h g).toGlobal (fun t _=>
    (msb_scale (n:=n) (by omega)).rates (by omega) (appendix_raw h g t).1),
    fun t=>(appendix_raw h g t).2⟩

#print axioms paper_wide
#print axioms appendix_wide
end LP.Wide
