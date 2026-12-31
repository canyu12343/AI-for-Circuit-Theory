import BiFee
import BhLooseExact

namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {n:Nat} {u:Int→Nat}

theorem signed_metric (n:Nat) (c:Cell) :
    metric 0 span n c≤signedCharge n c:=by
  rw [metric,signedCharge,offset,normalCarry]
  split <;> split <;>omega

theorem j_metric (n:Nat) (c:Cell) : metric n (msb n) n c≤jCharge n c:=by
  rw [as_metric,cutless,jCharge];omega

theorem j_nonnegative (n:Nat) (c:Cell) : 0≤jCharge n c:=by
  have h:normalGain c≤c.p:=by unfold normalGain;split <;>omega
  rw [jCharge,carry]
  split <;>omega

theorem signed_wide (h:8≤n) :
    Frontier n (signedCharge n) ∧
    (∀l,Feasible26 l→l.length=26→Exact26 n (signedCharge n) l):=by
  have q {t:Net} (s:Feasible26 t):=all_regular span_scale
    (show 8≤(n:Int) by omega) s.1.1 (f:=signedCharge n) (fun c _=>signed_metric n c)
  have v:=frontier (signed_minimum h).toGlobal (fun _ s=>(q s).1)
  exact ⟨v,fun t s len=>(v.all t s).ordinary len (q s).2⟩

theorem j_wide (h:8≤n) :
    Frontier n (jCharge n) ∧
    (∀l,Feasible26 l→l.length=26→Exact26 n (jCharge n) l):=by
  have q {t:Net} (s:Feasible26 t):=all_regular (msb_scale (n:=n) (by omega))
    (show 8≤(n:Int) by omega) s.1.1 (f:=jCharge n) (fun c _=>j_metric n c)
  have v:=frontier (j_minimum h).toGlobal (fun _ s=>(q s).1)
  exact ⟨v,fun t s len=>(v.all t s).ordinary len (q s).2⟩

theorem active_nonnegative (n:Nat) (c:Cell) : 0≤activeCharge n c:=by
  have:=Loose.gain_cap (position n) c
  rw [activeCharge,carry];split <;>omega

theorem active_floor (n:Nat) (ok:c.ok) : appendix n c≤activeCharge n c:=by
  have p:0<msb n c.z:=by rw [msb];omega
  have q:0<msb n c.y:=by rw [msb];omega
  have lim:=Loose.gain_cap (position n) c
  rw [appendix,activeCharge]
  split
  · next d=>
    rw [gap_carry ok d.1 d.2];omega
  next k=>
    have short:¬Loose.long (position n) c:=by
      rintro ⟨op,l⟩
      rw [position] at l
      exact k ⟨op,by omega⟩
    have:=Loose.short_limit short
    rw [cutless]
    have:position n c.z=msb n c.z-1:=rfl
    omega

theorem active_raw (h:8≤n) (s:Feasible26 l) :
    Formula n (msb n) n (activeCharge n) l ∧ Reserve n 1 (activeCharge n) l:=by
  have raw:=appendix_raw h (f:=appendix n) ⟨fun _=>Int.le_refl _,fun _ _=>rfl⟩ l
  have ext {d:Cell} (m:d∈l):=active_floor n (inputs s.1.1 s.2.1 m).1
  constructor
  · intro c m
    rcases raw.1 c m with h|⟨op,p,g,t⟩
    · exact .inl (Int.le_trans h (ext m))
    exact .inr ⟨op,p,g,Int.le_trans t (ext m)⟩
  intro a m u x y disc
  have sy:=(msb_scale (n:=n) (by omega)).poolEq _ y
  have v:=disc.2.1
  have lower:=ext m
  rw [appendix,ite_eq_left ⟨disc.1,by omega⟩] at lower
  exact lower

theorem active_wide (h:8≤n) :
    Frontier n (activeCharge n) ∧ ∀l,Feasible26 l→Reserve n 1 (activeCharge n) l:=by
  exact ⟨frontier (active_minimum h).toGlobal (fun _ s=>
    (msb_scale (n:=n) (by omega)).rates (by omega) (active_raw h s).1),
    fun _ s=>(active_raw h s).2⟩

theorem padded_raw (s:Feasible26 l) (p:Loose.Realized n u f l) :
    Formula n (msb n) n f l:=by
  have low {x:Int} (m:x∈1::labels l):msb n x≤u x+1:=
    cap_le (p.2.1 _ m) (by omega)
  intro c m
  have bill:=Loose.cost_lower (p.2.2 c m)
  obtain ⟨_,x,y,z,_⟩:=inputs s.1.1 s.2.1 m
  have X:=low x
  have Y:=low y
  have Z:=low (List.mem_cons_of_mem _ z)
  by_cases d:Loose.long u c
  · have:=Loose.nonnegative u c
    have:=d.2
    exact .inr ⟨d.1,by omega,by omega,by omega⟩
  left
  have g:=Loose.short_limit d
  rw [Loose.padCost,Loose.padCarry] at bill
  rw [metric]
  split <;> split at bill <;>omega

theorem padded_wide (h:8≤n) (s:Feasible26 l) (p:Loose.Realized n u f l) :
    Outcome n f l:=by
  apply unbounded s ((msb_scale (n:=n) (by omega)).rates (by omega) (padded_raw s p))
  intro fit len
  have o:=p.outcome ⟨s.1,fit,s.2.1⟩ h
  obtain ⟨lo,hit⟩:=o.2.1 len
  exact ⟨lo,fun e=>⟨exact_labels (hit e).1 labels26 (Nat.le_of_eq len),(hit e).2⟩⟩

#print axioms signed_wide
#print axioms j_wide
#print axioms active_wide
#print axioms padded_wide
end LP.Wide
