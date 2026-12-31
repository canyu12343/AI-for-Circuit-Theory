import BgGlobal
namespace LP
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

variable {n:Nat} {b u:Int} {f g:Cell→Int} {c:Cell} {l:Net} {q:Bool}

structure Local (c:Cell) : Prop where
  ok:c.ok
  x:c.x∈1::paired
  y:c.y∈1::paired
  z:c.z∈1::paired
  nr:c.z≠1
  nx:c.z≠c.x
  ny:c.z≠c.y

theorem Local.safe (m:Local c) :
    c.p≤4+span c.y ∧ normalGain c≤4+span c.z:=by
  have gate:=all27.covers c m.ok m.x m.y m.z m.nr m.nx m.ny
  have a:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1).1
  rw [WordBits.Lowpass.safe,decide_eq_true_eq] at a
  exact a

theorem Local.gap (m:Local c) (h:8≤n) : c.p<msb n c.y ∧ normalGain c<msb n c.z:=by
  have a:=m.safe
  have r:=List.all_eq_true.mp widths27
  rw [scale (r _ m.y) (by omega),scale (r _ m.z) (by omega)]
  omega

theorem Local.cutless_eq (m:Local c) (h:8≤n) (b:Int) :
    cutless n b c=b+offset c:=by
  change cutless n b c=b+offset c
  have p:=(m.gap h).1
  have r:=List.all_eq_true.mp widths27
  have good:WordBits.Lowpass.safe c=true:=decide_eq_true m.safe
  rw [←as_cutless (.inr (Nat.le_of_lt p)),tariff,
    delta_exact (by omega) (r _ m.x) (r _ m.y) (r _ m.z) good]

theorem Local.tag {D:List Int} (ok:Solves l D)
    (nd:(1::D).Nodup) (sub:D⊆paired) (len:l.length≤D.length) (m:c∈l) : Local c:=by
  have p:=exact_labels ok nd len
  have a:=p.cons 1
  obtain ⟨t,x,y,z,nx,ny⟩:=inputs ok.1 (a.symm.nodup nd) m
  have bigger:1::labels l⊆1::paired:=by
    intro u v
    rcases List.mem_cons.mp (a.subset v) with rfl|w
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (sub w)
  have e:c.z≠1:=fun eq=>(List.nodup_cons.mp nd).1 (eq ▸ p.subset z)
  exact ⟨t,bigger x,bigger y,bigger (List.mem_cons_of_mem _ z),e,nx,ny⟩

theorem compare_fixed {D:List Int} {v:Int} {d:Nat} {w:Net}
    (nd:(1::D).Nodup) (sub:D⊆paired)
    (tight:∀c:Cell,Local c→g c≤f c ∧ (c.r=0→f c=g c))
    (old:OptimumAt D D.length w g v d) : OptimumAt D D.length w f v d:=by
  have agreement {t:Net} (a:Solves t D) (len:t.length≤D.length) : total g t≤total f t:=by
    have all:∀c∈t,g c≤f c:=fun c m=>(tight c (Local.tag a nd sub len m)).1
    clear a len
    induction t with
    | nil=>exact Int.le_refl _
    | cons c t ih=>
      rw [total_cons,total_cons]
      exact Int.add_le_add (all c List.mem_cons_self) (ih fun _ m=>all _ (List.mem_cons_of_mem _ m))
  obtain ⟨o,fit,len,value,depth,step⟩:=old
  have lenw:=Nat.le_of_eq len
  have left:=((step w o lenw).2.2 value).1
  have ew:w.map f=w.map g:=List.map_congr_left fun c m=>
    (tight c (Local.tag o nd sub lenw m)).2 (left c m)
  have exactw:total f w=v:=by rw [total,ew];exact value
  refine ⟨o,fit,len,exactw,depth,?_⟩
  intro t ok m
  have s:=step t ok m
  have lb:=s.2.1
  have cmp:=agreement ok m
  exact ⟨s.1,Int.le_trans lb cmp,fun h=>s.2.2 (by omega)⟩

def Matches (b:Int) (f:Cell→Int) :=
  ∀c:Cell,Local c→b+offset c≤f c ∧ (c.r=0→f c=b+offset c)

theorem Matches.fixed (h:Matches b f) : Fixed b f:=by
  have src:=fixed_prices (n:=8) (by decide) (base_charge 8 b)
  have tight:∀c,Local c→tariff 8 b c≤f c ∧ (c.r=0→f c=tariff 8 b c):=by
    intro c m
    rw [as_cutless (.inr (Nat.le_of_lt (m.gap (n:=8) (by decide)).1)),m.cutless_eq (by decide)]
    exact h c m
  exact ⟨compare_fixed labels25 (by decide +kernel) tight src.small,
    compare_fixed labels26 (by decide +kernel) tight src.middle,
    compare_fixed labels27 (by decide +kernel) tight src.large⟩

theorem Policy.increase (s:Policy q b u g) (h:∀c:Cell,Clean c→g c≤f c) :
    Policy q b u f:=
  ⟨s.lo,s.nonneg,s.expensive,s.extra,fun c x t=>Int.le_trans (s.dropped_cost c x t) (h c x),
    fun c x t=>Int.le_trans (s.ordinary c x t) (h c x)⟩

theorem full_charge (m:Matches b f) (lo:8≤b) (h:∀c:Cell,Clean c→floorCost b c≤f c) :
    Sharp b f:=by
  have s:Policy true b (b-3) f:=by
    refine ⟨lo,by omega,fun _=>Int.le_refl _,by intro e;contradiction,?_,fun c t _=>h c t⟩
    intro c t k
    exact Int.le_trans (fair_ordinary t k _) (h c t)
  exact sharp_cost s (by omega) m.fixed

end LP
