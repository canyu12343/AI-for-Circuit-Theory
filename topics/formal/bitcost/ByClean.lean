import ByConstruct
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

variable {B:Int} {f:Cell→Int}

theorem cost_basis (n:Nat) (B:Int) (l:Net) :
    total (tariff n B) l=(l.length:Int)*B+total (delta n) l:=by
  induction l with
  | nil=>simp [total]
  | cons c l ih=>
    rw [total_cons,total_cons,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,tariff]
    omega

/-- A repeated label allows a shorter graph with no increase in any
    nonnegative per-gate tariff. -/
theorem shorten (cl:Legal l) (fit:Fits l w) (ng:∀c∈l,0≤f c) (nd:¬(1::labels l).Nodup) :
    ∃t:Net,Legal t ∧ Fits t w ∧ t.length<l.length ∧ 1::labels l⊆1::labels t ∧
      total f t≤total f l:=by
  induction cl with
  | base=>exact (nd (by simp [labels])).elim
  | @step c l old x y ok ih=>
    rw [total_cons]
    by_cases rep:c.z∈1::labels l
    · refine ⟨l,old,fit.tail,by simp,?_,by have:=ng c List.mem_cons_self;omega⟩
      intro v m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      rcases List.mem_cons.mp m with rfl|m
      · exact rep
      exact List.mem_cons_of_mem _ m
    have prev:¬(1::labels l).Nodup:=fun e=>nd ((List.Perm.swap _ _ _).nodup (List.nodup_cons.mpr ⟨rep,e⟩))
    obtain ⟨t,leg,ft,len,sub,cost⟩:=ih fit.tail (fun _ m=>ng _ (List.mem_cons_of_mem _ m)) prev
    refine ⟨c::t,.step leg (sub x) (sub y) ok,insert ft (fit _ List.mem_cons_self),
      by rw [List.length_cons,List.length_cons];omega,?_,by rw [total_cons];omega⟩
    intro v m
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_self
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    have a:=sub (List.mem_cons_of_mem _ m)
    exact List.mem_cons.mpr ((List.mem_cons.mp a).imp_right (List.mem_cons_of_mem _))

theorem below_threshold (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) : (w:Int)<threshold a k:=by
  have e:=Int.mul_le_mul_of_nonneg_right (show (2:Int)≤k-1 by omega)
    (show 0≤(a:Int)+k-2 by omega)
  unfold threshold;omega

/-- Reprice all cells with the artificial base b=w. This keeps the exact
    delta budget and makes every k-word graph strictly more expensive. -/
theorem normalize (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (ok:Solves l (targets a k)) (fit:Fits l w) (len:l.length=k+1)
    (low:total (delta n) l≤w) : MatchNet a k n w l:=by
  refine ⟨v,ha,hk,hw,hn,ok,fit,?_,len,low⟩
  apply Classical.byContradiction
  intro dup
  have tw:2≤n:=by omega
  have ng:∀c∈l,0≤tariff n w c:=fun _ m=>(ok.1.proper tw hn fit m).tariff_nn (Int.le_refl _)
  obtain ⟨t,leg,_,lt,sub,cost⟩:=shorten ok.1 fit ng dup
  have solved:Solves t (targets a k):=⟨leg,fun _ m=>sub (ok.2 m)⟩
  have perm:=perm_short v solved (by omega)
  have wt:=below_threshold ha hk hw
  have eq:=crossing hw w
  rw [total_perm (f:=tariff n w) perm,(prices v (by omega) hw tw w).1,cost_basis,len,Int.natCast_succ] at cost
  unfold priceS at eq
  omega

theorem lower_tariff (p:AddRight n B f) (l:Net) :
    (l.length:Int)*B+total (delta n) l≤total f l:=by
  rw [←cost_basis]
  exact raise_price p l

theorem equal_tariff (p:AddRight n B f) (m:∀c∈l,c.r=0) :
    total f l=(l.length:Int)*B+total (delta n) l:=by
  rw [←cost_basis]
  induction l with
  | nil=>rfl
  | cons c l ih=>
    rw [total_cons,total_cons,p.2 c (m c List.mem_cons_self),ih (fun _ e=>m _ (List.mem_cons_of_mem _ e))]

theorem normalize_tariff (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (p:AddRight n B f) (ok:Solves l (targets a k)) (fit:Fits l w) (len:l.length=k+1)
    (low:total f l≤priceS w k B) : MatchNet a k n w l:=by
  apply normalize v ha hk hw hn ok fit len
  have:=lower_tariff p l
  rw [len,Int.natCast_succ] at this
  unfold priceS at low
  omega

#print axioms normalize_tariff

end WordBits.ByCase
