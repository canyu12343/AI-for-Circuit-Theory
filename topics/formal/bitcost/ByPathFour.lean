import ByPathBill
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {u₀:Int}

theorem pair_fee (v:Valid a k) (ok:Solves l (targets a k))
    (used:u₀∈labels l) (away:u₀∉targets a k) (len:l.length=k+1)
    (cl:Clean a n w u₀ l) (hw:w+2=a+2*k)
    (h:Size k D H L) (five:5≤k) (ord:Ordinary n 1 u₀ x y l) :
    need w H L≤total (delta n) l:=by
  have:=h.bill v hw five
  have f:=invoice v ok used away len cl (by omega) ord (shallow_fee cl) (.inl rfl)
  simp only [losses,Int.natCast_one] at f
  omega

theorem odd_notice (cl:Clean a n w (M b) l) (hb:3≤b) (ob:b%2=1)
    (small:q≤1)
    (cover:∀i,InBand a i→Near b i→M i=x ∨ M i=y) :
    Ordinary n q (M b) x y l:=by
  intro c m ne
  obtain ⟨t,g,_⟩:=cl.at_cell m
  obtain ⟨i,hi,out⟩:=g.pool List.mem_cons_self ne
  by_cases hit:Near b i
  · right;rw [out];exact cover i hi hit
  have:=hi.1;have:=cl.high
  left
  rw [out,span_M (by omega),odd_forced g hb ob hi out hit,direct_delta g.two (by omega)]
  omega

theorem odd_pair (cl:Clean a n w (M b) l) (hb:3≤b) (ob:b%2=1) (small:q≤1) :
    ∃x y,Ordinary n q (M b) x y l:=by
  by_cases low:b<a
  · refine ⟨M (b+1),M (2*b),odd_notice cl hb ob small ?_⟩
    intro i hi near
    unfold InBand at hi
    unfold Near at near
    rcases (show i=b+1 ∨ i=2*b by omega) with rfl|rfl <;> simp
  refine ⟨M (b-1),M (b+1),odd_notice cl hb ob small ?_⟩
  intro i hi near
  unfold InBand at hi
  unfold Near at near
  rcases (show i=b-1 ∨ i=b+1 by omega) with rfl|rfl <;> simp

/-- Depth two allows a useful auxiliary only in the first layer. -/
theorem first_or_direct (cl:Clean a n w u₀ l) (lv:Levels l s 2) :
    Ordinary n 1 u₀ 1 1 l ∨ ∀c∈l,c.z=u₀→c.x=1 ∧ c.y=1:=by
  by_cases early:s u₀≤1
  · right
    intro c m e
    obtain ⟨t,g,sub⟩:=cl.at_cell m
    obtain ⟨_,px,py,_⟩:=g.step
    have d:=(lv c m).1
    have rule:∀{z},z∈1::labels t→s z<1→z=1:=by
      intro z h small
      rcases List.mem_cons.mp h with r|r
      · exact r
      obtain ⟨p,prev,rfl⟩:=List.mem_map.mp r
      have:=(lv p (sub (List.mem_cons_of_mem _ prev))).1
      omega
    rw [e] at d
    exact ⟨rule px (by omega),rule py (by omega)⟩
  left
  intro c m ne
  obtain ⟨t,g,_⟩:=cl.at_cell m
  obtain ⟨p,mx,my,fresh⟩:=g.step
  obtain ⟨i,hi,z⟩:=g.pool List.mem_cons_self ne
  have:=hi.1;have:=cl.high
  obtain ⟨e,up⟩:=lv c m
  have nx:c.x≠u₀:=by intro f;rw [f] at e;omega
  have ny:c.y≠u₀:=by intro f;rw [f] at e;omega
  have dir:=forced (by omega) hi (g.tail.node mx nx) (g.tail.node my ny)
    (fun e=>fresh (e.symm ▸ mx)) p.ok z
  left
  rw [z,span_M (by omega),dir,direct_delta p.two (by omega)]
  omega

theorem four (v:Valid a 4) (ok:Solves l (targets a 4))
    (used:u₀∈labels l) (away:u₀∉targets a 4) (len:l.length=4+1)
    (cl:Clean a n w u₀ l) (hw:w=a+6)
    (lv:Levels l s 2)
    (no:∀j,2≤j→j%2=0→u₀≠M j) :
    (2:Int)*a+6≤total (delta n) l:=by
  have ha:8≤a:=by have:=v.span;have:=v.even;omega
  have easy:Ordinary n 1 u₀ 1 1 l→(2:Int)*a+6≤total (delta n) l:=by
    intro ord
    have sum:=invoice v ok used away len cl (by omega) ord (shallow_fee cl) (.inl rfl)
    simp only [losses,ite_eq_right v.away] at sum
    omega
  rcases first_or_direct cl lv with ord|roots
  · exact easy ord
  obtain ⟨c,m,e⟩:=List.mem_map.mp used
  have g:=cl.legal.proper cl.two cl.hn cl.fit m
  obtain ⟨x,y⟩:=roots c m e
  have big:1<c.z:=by
    have:=cl.notone used;have:=g.out.1;omega
  rcases roots_case g big x y with r|pl|⟨hb,dir⟩
  · exact (no 2 (by decide) (by decide) (e.symm.trans r)).elim
  · apply easy
    intro d md ne
    obtain ⟨t,h,_⟩:=cl.at_cell md
    obtain ⟨i,hi,z⟩:=h.pool List.mem_cons_self ne
    have:=hi.1
    left;rw [z,span_M (by omega)]
    exact plus_price h (e ▸ pl) hi z
  have eq:u₀=M c.p:=e.symm.trans (congrArg Cell.z dir)
  have ob:c.p%2=1:=by
    by_cases even:c.p%2=0
    · exact (no c.p hb even eq).elim
    omega
  have upper:3≤c.p:=by omega
  have pay:∀f∈l,f.z=u₀→(c.p:Int)≤delta n f:=by
    intro f m' e'
    obtain ⟨t,d,_⟩:=cl.at_cell m'
    obtain ⟨x',y'⟩:=roots f m' e'
    have big':1<f.z:=by omega
    rcases roots_case d.step.1 big' x' y' with r|pl|⟨h',t'⟩
    · have:=M_eq3 (eq.symm.trans (e'.symm.trans r));omega
    · exact (pl.noM hb (e'.trans eq)).elim
    have:=M_inj ((congrArg Cell.z t').symm.trans (e'.trans eq))
    rw [t',direct_delta cl.two h'];omega
  subst eq
  have safe:∀i,InBand a i→¬Pick i (M c.p):=by
    intro i h p
    have:=exclusive p (whole c.p)
    have:=h.2.2
    omega
  by_cases far:c.p+1<a
  · have ord:Ordinary n 0 (M c.p) (M (2*c.p)) 1 l:=by
      apply odd_notice cl upper ob (by decide)
      intro i h near
      unfold InBand at h
      unfold Near at near
      left;rw [show i=2*c.p by omega]
    have f:=invoice v ok used away len cl (by omega) ord pay (.inr safe)
    simp only [losses,ite_eq_right v.away] at f
    omega
  obtain ⟨r,t,ord⟩:=odd_pair cl upper ob (q:=0) (by decide)
  have f:=invoice v ok used away len cl (by omega) ord pay (.inr safe)
  unfold losses at f
  omega

#print axioms four
end WordBits.Frontier
