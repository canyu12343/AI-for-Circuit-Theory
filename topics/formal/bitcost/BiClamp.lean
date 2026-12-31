import BiDummy
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {n:Nat} {g:Cell→Int}

/-- A literal manuscript extension can become negative outside its
    intended search widths. This independent floor forbids that effect. -/
def clamp (f:Cell→Int) (c:Cell):Int:=max 0 (f c)

theorem no_negative (f:Cell→Int) (c:Cell) : 0≤clamp f c:=by rw [clamp];omega

theorem above (f:Cell→Int) (c:Cell) : f c≤clamp f c:=by rw [clamp];omega

theorem Outcome.clamped (r:Outcome b f l) : Outcome b (clamp f) l:=by
  have cmp:=total_increase (l:=l) (f:=f) (g:=clamp f) (fun c _=>above f c)
  refine ⟨Int.le_trans r.budget cmp,?_⟩
  intro k
  rcases r.one k with g|⟨c,m,h,x,y,u,d,w⟩
  · exact .inl (g.increase (fun t _=>above f t))
  have eq:clamp f c=f c:=by rw [clamp];have:=d.2.2;omega
  exact .inr ⟨c,m,h,x,y,u,by rw [eq];exact d,by omega⟩

def Stable (b:Int) (f:Cell→Int) := ∀c:Cell,Local c→b+offset c≤f c

theorem Stable.positive (a:Stable b f) (low:8≤b) (k:Local c) : 0≤f c:=by
  have cap:=k.safe.2
  have h:=a _ k
  rw [offset,normalCarry] at h
  split at h <;>omega

theorem Stable.agree {T:List Int} (a:Stable b f) (low:8≤b)
    (s:Solves l T) (nd:(1::T).Nodup) (sub:T⊆paired) (len:l.length≤T.length) :
    total (clamp f) l=total f l:=by
  have eq:l.map (clamp f)=l.map f:=by
    apply List.map_congr_left
    intro c m
    have:=a.positive low (Local.tag s nd sub len m)
    rw [clamp];omega
  rw [total,eq];rfl

theorem Frontier.clamped (r:Frontier b f) (low:8≤b) (a:Stable b f) : Frontier b (clamp f):=by
  have x:=r.small
  have y:=r.middle
  have z:Solves lp26 augmented:=by
    have is:∀u∈augmented,u∈1::labels lp26:=by decide +kernel
    exact ⟨y.feasible.1.1,fun _ m=>is _ m⟩
  have s:=a.agree low x.feasible.1 labels25 (by decide +kernel) (Nat.le_of_eq x.len)
  have t:=a.agree low z labels26 (by decide +kernel) (Nat.le_of_eq y.len)
  exact ⟨⟨x.feasible,s.trans x.bill,x.len,x.height⟩,
    ⟨y.feasible,t.trans y.bill,y.len,y.height⟩,r.used,fun t v=>(r.all t v).clamped⟩

theorem clamp_money (r:Frontier b (clamp f)) (pay:Any26 b d f)
    (low:0≤d) (cheap:f (dummy n)=d) : Any26 b d (clamp f):=by
  refine ⟨fun t s k=>Int.le_trans (pay.1 t s k)
    (total_increase (fun _ _=>above _ _)),?_⟩
  by_cases h:25*b+59+d≤26*b+42
  · have x:=extra_ok n
    refine ⟨extra n,x.1,x.2,?_⟩
    rw [extra,total_cons,r.small.bill,clamp,cheap];omega
  have m:=r.middle
  exact ⟨lp26,⟨m.feasible.1,m.feasible.2.2,Nat.le_of_eq m.len⟩,m.len,by rw [m.bill];omega⟩

theorem manuscript_stable (h:8≤n) (g:AddRight n b f) : Stable b f:=by
  intro c m
  have l:=g.1 c
  rw [as_cutless (.inr (Nat.le_of_lt (m.gap h).1)),m.cutless_eq h] at l
  exact l

theorem paper_clamp (h:8≤n) (g:AddRight n ((n:Int)+1) f) :
    Frontier ((n:Int)+1) (clamp f) ∧ Any26 ((n:Int)+1) 1 (clamp f):=by
  have r:=(manuscript_wide h g).1.clamped (by omega) (manuscript_stable h g)
  exact ⟨r,clamp_money (n:=n) r (manuscript_any h g) (by decide) (by rw [dummy_charge h g];omega)⟩

theorem shift_clamp (h:8≤n) (g:AddRight n n f) :
    Frontier n (clamp f) ∧ Any26 n 0 (clamp f):=by
  have r:=(shifted_wide h g).clamped (by omega) (manuscript_stable h g)
  exact ⟨r,clamp_money (n:=n) r (shifted_any h g) (by decide) (by rw [dummy_charge h g];omega)⟩

theorem appendix_clamp (h:8≤n) (g:AppendixRight n f) :
    Frontier n (clamp f) ∧ Any26 n 1 (clamp f):=by
  have st:Stable n f:=by
    intro c m
    have fee:=g.1 c
    have ne:¬(c.op=.plus ∧ msb n c.y≤c.p):=by have:=(m.gap h).1;omega
    rw [appendix,ite_eq_right ne,m.cutless_eq h] at fee
    exact fee
  have r:=(appendix_wide h g).1.clamped (by omega) st
  exact ⟨r,clamp_money r (appendix_any h g) (by decide) (dummy_appendix h g)⟩

theorem signed_clamp (h:8≤n) :
    Frontier n (clamp (signedCharge n)) ∧
    (∀l,Feasible26 l→l.length=26→Exact26 n (clamp (signedCharge n)) l):=by
  have st:Stable n (signedCharge n):=by
    intro c _
    rw [signedCharge];split <;>omega
  have r:=signed_wide h
  exact ⟨r.1.clamped (by omega) st,
    fun t s k=>(r.2 t s k).increase (fun _ _=>above _ _)⟩

#print axioms paper_clamp
#print axioms appendix_clamp
#print axioms signed_clamp
end LP.Wide
