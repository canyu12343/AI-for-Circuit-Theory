import BySeed
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

/-- The sole permitted gate at each index i when the direct center is b. -/
def route (b i:Nat) : Cell :=
  if i=b then direct i else if b<i then extend (i-2) else down i

theorem route_out (b:Nat) (h:2≤i) : (route b i).z=M i:=by
  unfold route
  split
  · rfl
  split
  · change M (i-2+2)=M i
    rw [show i-2+2=i by omega]
  rfl

structure Center (a b:Nat) (l:Net) : Prop where
  band:InBand a b
  root:direct b∈l
  all:∀c∈l,c=helper ∨ ∃i,InBand a i ∧ c=route b i

theorem Center.add (h:Center a b l) (v:c=helper ∨ ∃i,InBand a i ∧ c=route b i) :
    Center a b (c::l):=by
  refine ⟨h.band,List.mem_cons_of_mem _ h.root,?_⟩
  intro f m
  rcases List.mem_cons.mp m with rfl|m
  · exact v
  exact h.all f m

theorem Center.member (h:Center a b l) (hi:3≤i) (ha:6≤a) (m:M i∈labels l) :
    route b i∈l:=by
  obtain ⟨c,mc,out⟩:=List.mem_map.mp m
  rcases h.all c mc with r|⟨j,hj,f⟩
  · rw [r] at out
    have:=M_eq3 (show M i=3 from out.symm);omega
  have:=hj.1
  rw [f,route_out _ (by omega)] at out
  have:=M_inj out
  subst j
  exact f ▸ mc

theorem Center.direct (h:Center a b l) (mem:direct i∈l) : i=b:=by
  rcases h.all _ mem with f|⟨j,_,e⟩
  · simp [WordBits.direct,helper] at f
  unfold route at e
  split at e
  · have:=congrArg Cell.p e;change i=j at this;omega
  split at e <;> simp [WordBits.direct,extend,down] at e

theorem Center.aligned (h:Center a b l) (g:Clean a n w 3 (c::l)) (hi:InBand a i)
    (z:c.z=M i) (hj:InBand a j) (m:M j∈labels l)
    (e:(i=j+2 ∧ c=extend j) ∨ (j=i+2 ∧ c=down i)) : c=route b i:=by
  have ha:=g.high
  have:=hj.1
  have:=hi.1
  have eb:=h.band.2.2
  have ei:=hi.2.2
  have py:=Many.prev g.tail.legal (h.member (by omega) ha m)
  have fresh:M i∉1::labels l:=z ▸ g.step.2.2.2
  rcases e with ⟨ij,r⟩|⟨ji,r⟩
  · have lt:b<i:=by
      by_cases bad:i≤b
      · rw [route,ite_eq_right (by omega),ite_eq_right (by omega)] at py
        change M (j+2)∈1::labels l at py
        exact (fresh (ij.symm ▸ py)).elim
      omega
    rw [route,ite_eq_right (by omega),ite_eq_left lt,show i-2=j by omega]
    exact r
  have lt:i<b:=by
    by_cases bad:b≤i
    · rw [route,ite_eq_right (by omega),ite_eq_left (by omega),show j-2=i by omega] at py
      exact (fresh py).elim
    omega
  rw [route,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact r

theorem Tight.outline (q:Tight a n w 3 l d) :
    (∀c∈l,c=helper) ∨ ∃b,Center a b l:=by
  induction l generalizing d with
  | nil=>exact .inl (fun _ m=>(List.not_mem_nil m).elim)
  | cons c l ih=>
    have ha:=q.high
    by_cases z:c.z=3
    · have f:=q.free z
      rcases ih (q.head_u z).1 with only|⟨b,h⟩
      · left
        intro t m
        rcases List.mem_cons.mp m with rfl|m
        · exact f
        exact only t m
      exact .inr ⟨b,h.add (.inl f)⟩
    obtain ⟨i,hi,out⟩:=q.pool List.mem_cons_self z
    have:=hi.1
    obtain ⟨e,t,_,pay⟩:=q.head_t z
    rcases q.form hi out with dir|⟨j,hj,m,adj⟩
    · have p:delta n c=i:=by rw [dir,direct_delta q.two (by omega)]
      have cap:=q.price_cap z out (by omega)
      rcases ih t with only|⟨b,h⟩
      · refine .inr ⟨i,hi,List.mem_cons.mpr (.inl dir.symm),?_⟩
        intro f mf
        rcases List.mem_cons.mp mf with rfl|mf
        · exact .inr ⟨i,hi,by rw [route,ite_eq_left rfl];exact dir⟩
        exact .inl (only f mf)
      have:=h.band.1
      have mb:M b∈labels l:=List.mem_map.mpr ⟨_,h.root,rfl⟩
      have:=t.extract mb (by omega)
      omega
    rcases ih t with only|⟨b,h⟩
    · obtain ⟨f,mf,y⟩:=List.mem_map.mp m
      rw [only f mf] at y
      have:=M_eq3 (show M j=3 from y.symm)
      have:=hj.1;omega
    exact .inr ⟨b,h.add (.inr ⟨i,hi,h.aligned q.toClean hi out hj m adj⟩)⟩

theorem MatchNet.center (s:MatchNet a k n w l) : ∃b,Center a b l:=by
  rcases s.only_seed.2.outline with only|h
  · obtain ⟨_,m⟩:=last_index s.v s.hk s.hw s.sol
    obtain ⟨f,mf,y⟩:=List.mem_map.mp m
    rw [only f mf] at y
    have:=M_eq3 (show M w=3 from y.symm)
    have:=s.hw;have:=s.hk;have:=s.ha;omega
  exact h

#print axioms MatchNet.center

end WordBits.ByCase
