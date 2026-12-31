import ByBarrier
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

open WordBits.Many
variable {G:Net} {C D:Cell} {B:Int}

variable {f:Cell→Int} {m:Nat}

/-- Even at the smallest allowed base tariff, a third length cannot tie. -/
theorem at_boundary (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) : SharpMany a k n w w:=by
  intro G sol fit nd len
  have ctx:Context a k n w G:=⟨v,hn,by omega,nd,sol.1,fit⟩
  by_cases under:total (tariff n w) G≤priceS w k w
  · obtain ⟨two,pay,lo⟩:=parity_split ctx sol len under
    obtain ⟨C,D,perm,z⟩:=one_odd_aux ctx hk hw sol two lo
    have br:=barrier ctx ha (by omega) perm z pay lo
    have:=barrier_short ctx br ctx.leg (List.Sublist.refl _)
    omega
  omega

/-- Exact classification of every optimum. Legal topological orders
    of the same labeled dataflow are represented by List.Perm. -/
theorem classification (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (ok:Solves l (targets a k)) (fit:Fits l w) :
    Best w (targets a k) f l ↔ Normal a k B l:=by
  apply normal_iff v ha hk hw hn hb p ok fit
  by_cases e:(w:Int)=B
  · rw [←e];exact at_boundary v ha hk hw hn
  exact above v hw hn (by omega)

theorem centered_best (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (hm:m<k) :
    Best w (targets a k) f (centered a k m) ↔ B≤threshold a k:=by
  have h:=centered_built ha hw hn hm
  rw [classification v ha hk hw hn hb p h.solves h.fit]
  have len:=(build_short v.large (k:=k) (w:=w) (by omega)).2.2.2
  constructor
  · rintro (⟨_,perm⟩|⟨e,_⟩)
    · have:=perm.length_eq;have:=h.len;omega
    exact e
  exact fun e=>.inr ⟨e,m,hm,List.Perm.refl _⟩

theorem centered_distinct (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    {m h:Nat} (hm:m<k) (hh:h<k) :
    (centered a k m).Perm (centered a k h) ↔ m=h:=
  ⟨index_unique v ha hk hw hn hm hh,fun e=>by subst h;rfl⟩

#print axioms at_boundary
#print axioms centered_best
#print axioms classification
#print axioms centered_distinct

end WordBits.ByCase
