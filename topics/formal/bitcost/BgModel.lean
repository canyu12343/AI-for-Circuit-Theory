import BgPrices
namespace LP
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

variable {n:Nat} {b:Int} {f g:Cell→Int} {c:Cell} {l:Net} {q:Bool}

def reserve (n:Nat) (b:Int) : Int := if 10≤n then b-3 else b-n

theorem reserve_le (h:8≤n) (b:Int) : reserve n b≤b-3:=by
  unfold reserve;split <;>omega

theorem manuscript_policy (h:8≤n) (lo:(n:Int)≤b) (hi:b≤(n:Int)+1) (s:AddRight n b f) :
    Policy true b (reserve n b) f:=by
  have regular {c:Cell} (d:Clean c) (ok:c.op≠.plus ∨ c.p≤msb n c.y) :
      floorCost b c≤f c:=by
    have h1:=s.1 c
    rw [as_cutless ok] at h1
    exact Int.le_trans (cutless_le d h b) h1
  refine ⟨by omega,by unfold reserve;split <;>omega,?_,by intro x;contradiction,?_,?_⟩
  · intro e;unfold reserve;split <;>omega
  · intro t d m
    by_cases ok:t.op≠.plus ∨ t.p≤msb n t.y
    · exact Int.le_trans (reserve_le h b) (Int.le_trans (fair_ordinary d m b) (regular d ok))
    have op:t.op=.plus:=by grind
    have ne:¬t.p≤msb n t.y:=fun a=>ok (.inr a)
    obtain ⟨_,a,_,_,small⟩:=disjoint_price d h op (by omega)
    have v:=small (by omega)
    have price:=s.1 t
    rw [tariff,delta,units,baseCost,gain,op,ite_eq_right ne,a] at price
    dsimp only at price
    rw [reserve,ite_eq_right (by omega)]
    omega
  intro t d m
  apply regular d
  by_cases a:t.op=.plus
  · right;apply Nat.le_of_not_gt
    intro bad
    have x:=(disjoint_price d h a (Nat.le_of_lt bad)).2.2.2.1 (.inr bad)
    rw [m] at x;contradiction
  exact .inl a

def selected (n:Nat) := decide (9≤n)

def base_fee (n:Nat) : Int := if 11≤n then (n:Int)-3 else 1

/-- The minimum-position zero-based convention grants price one on
    disjoint additions. No numerical behavior of an ILP solver is assumed. -/
def appendix (n:Nat) (c:Cell) : Int :=
  if c.op=.plus ∧ msb n c.y≤c.p then 1 else cutless n n c

def AppendixRight (n:Nat) (f:Cell→Int) :=
  (∀c,appendix n c≤f c) ∧ (∀c,c.r=0→f c=appendix n c)

theorem appendix_policy (h:8≤n) (s:AppendixRight n f) :
    Policy (selected n) n (base_fee n) f:=by
  have e:8≤(n:Int):=by omega
  have free {c:Cell} (d:Clean c) (m:c.op=.plus ∧ msb n c.y≤c.p) :
      n≤10 ∧ dropped (selected n) c=true:=by
    obtain ⟨a,_,v,w,_⟩:=disjoint_price d h m.1 m.2
    refine ⟨a,?_⟩
    by_cases k:9≤n
    · rw [selected,decide_eq_true k];exact w (.inl k)
    rw [selected,decide_eq_false k];exact v
  refine ⟨e,by unfold base_fee;split <;>omega,?_,?_,?_,?_⟩
  · intro a;unfold base_fee;split <;>omega
  · intro a;rw [selected,decide_eq_false_iff_not] at a
    unfold base_fee;split <;>omega
  · intro t d m
    have p:=s.1 t
    rw [appendix] at p
    split at p
    · next a=>have:=(free d a).1;unfold base_fee;split <;>omega
    have lo:=fair_ordinary d m n
    have:=cutless_le d h n
    unfold base_fee;split <;>omega
  intro t d m
  have p:=s.1 t
  rw [appendix] at p
  split at p
  · next a=>have:=(free d a).2;rw [m] at this;contradiction
  exact Int.le_trans (cutless_le d h n) p

theorem pure_overlap {D:List Int} (h:8≤n) (ok:Solves l D)
    (nd:(1::D).Nodup) (sub:D⊆paired) (len:l.length≤D.length) (m:c∈l) :
    c.p<msb n c.y:=by
  have p:=exact_labels ok nd len
  have a:=p.cons 1
  obtain ⟨t,x,y,z,nx,ny⟩:=inputs ok.1 (a.symm.nodup nd) m
  have bigger:1::labels l⊆1::paired:=by
    intro u v
    rcases List.mem_cons.mp (a.subset v) with rfl|w
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (sub w)
  have e:c.z≠1:=fun eq=>(List.nodup_cons.mp nd).1 (eq ▸ p.subset z)
  have gate:=all27.covers c t (bigger x) (bigger y) (bigger (List.mem_cons_of_mem _ z)) e nx ny
  have sf:= (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1
  rw [safe,decide_eq_true_eq] at sf
  rw [scale (List.all_eq_true.mp widths27 _ (bigger y)) (by omega)]
  omega

theorem fixed_transfer {D:List Int} {v:Int} {d:Nat} {w:Net}
    (h:8≤n) (nd:(1::D).Nodup) (sub:D⊆paired)
    (eq:∀c:Cell,c.p<msb n c.y→g c=f c)
    (old:OptimumAt D D.length w g v d) : OptimumAt D D.length w f v d:=by
  have agreement {t:Net} (a:Solves t D) (len:t.length≤D.length) : total g t=total f t:=by
    have e:t.map g=t.map f:=List.map_congr_left (fun c m=>eq c (pure_overlap h a nd sub len m))
    rw [total,total,e]
  obtain ⟨o,fit,len,value,depth,step⟩:=old
  rw [agreement o (Nat.le_of_eq len)] at value
  refine ⟨o,fit,len,value,depth,?_⟩
  intro t ok m
  have s:=step t ok m
  rw [agreement ok m] at s
  exact s

def adjust (n:Nat) (b:Int) (f:Cell→Int) (c:Cell) :=
  if c.p<msb n c.y then f c else tariff n b c

theorem change_family (h:8≤n) (s:AddRight n b (adjust n b f)) : Fixed b f:=by
  have p:=fixed_prices (by omega) s
  have eq:∀c:Cell,c.p<msb n c.y→adjust n b f c=f c:=fun _ t=>ite_eq_left t
  exact ⟨fixed_transfer h labels25 (by decide +kernel) eq p.small,
    fixed_transfer h labels26 (by decide +kernel) eq p.middle,
    fixed_transfer h labels27 (by decide +kernel) eq p.large⟩

theorem appendix_fixed (h:8≤n) (s:AppendixRight n f) : Fixed n f:=by
  have eq (c:Cell) (p:c.p<msb n c.y) : appendix n c=tariff n n c:=by
    rw [appendix,ite_eq_right (by intro x;omega),as_cutless (.inr (Nat.le_of_lt p))]
  apply change_family h
  constructor
  · intro c
    rw [adjust]
    split
    · next p=>rw [←eq c p];exact s.1 c
    exact Int.le_refl _
  intro c a
  rw [adjust]
  split
  · next p=>rw [s.2 c a,eq c p]
  rfl

#print axioms manuscript_policy
#print axioms appendix_policy
#print axioms appendix_fixed
end LP
