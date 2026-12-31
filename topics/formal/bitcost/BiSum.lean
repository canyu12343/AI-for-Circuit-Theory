import BiRules
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {w:Int→Int}

def CoversLoss (a:Cell) (l:Net) (w:Int→Int):Prop :=
  (∀z,0≤w z) ∧ ∀c∈l,Debit a c→(c.p:Int)-slack c.z≤w c.z

theorem Read.local_bound (m:c∈l) (t:Read a c) (e:OrdinaryRead b c (f c))
    (cover:CoversLoss a l w) :
    b+(q25 c.z-w c.z)+contributions cuts25 c≤f c:=by
  have d:=ledger t.z
  have u:=contrib_limit c.z (c:=c) rfl
  have v:=cover.1 c.z
  rw [OrdinaryRead] at e
  split at e
  · next s=>
    rcases t.block with ⟨_,_,_,x,⟨_,eq⟩|⟨op,_⟩⟩|⟨_,pos,_⟩
    · by_cases lg:slack c.z<c.p
      · have:=cover.2 _ m ⟨t.z,x,t.ny,eq,lg⟩
        omega
      omega
    · have:=s.1;grind
    omega
  omega

theorem Outlier.account (o:Outlier l a) (r:Rates b f l) (cover:CoversLoss a l w) :
    25*b+59+f a-bill w≤total f l:=by
  let q:=fun z:Int=>if z=a.z then f a-b else q25 z-w z
  have sub:filter15⊆labels l:=fun _ m=>o.perm.symm.subset (List.mem_cons_of_mem _ m)
  have bound:=all_cuts cuts25 o.ok sub active25
  have localB (c:Cell) (m:c∈l) : b+q c.z+contributions cuts25 c≤f c:=by
    dsimp only [q]
    split
    · next same=>
      have z:=o.unique m same
      subst c
      rw [contrib_zero o.high]
      omega
    next ne=>
      by_cases used:reads a.z c
      · have t:=o.read m used
        exact t.local_bound m (r.use _ o.mem o.high _ m t) cover
      obtain ⟨ok,x,y,z,nx,ny⟩:=inputs o.ok o.distinct m
      have ux:=o.inPool x (fun e=>used (.inl e))
      have uy:=o.inPool y (fun e=>used (.inr e))
      have uz:=o.label z ne
      have step:=old_price ok ux uy uz nx ny
      have lower:=r.inPool _ m ux uy uz step.1
      have:=cover.1 c.z
      omega
  have main:=add_labels _ _ localB
  have len:l.length=26:=by
    have:=o.perm.length_eq
    rw [labels,List.length_map] at this
    exact this
  have he:filter15.map q=filter15.map (fun z=>q25 z-w z):=by
    apply List.map_congr_left
    intro z m
    have ne:z≠a.z:=fun e=>no_high o.high (e ▸ target m)
    simp [q,ne]
  have atz:q a.z=f a-b:=by simp [q]
  rw [prices_perm q o.perm,List.map_cons,List.sum_cons,atz,he,split_offset,len] at main
  have:=lower25
  rw [bill]
  omega

theorem max_debit (ex:∃c∈l,Debit a c) :
    ∃c∈l,Debit a c ∧ ∀t∈l,Debit a t→t.p≤c.p:=by
  induction l with
  | nil=>obtain ⟨_,m,_⟩:=ex;exact (List.not_mem_nil m).elim
  | cons u t ih=>
    by_cases m:∃c∈t,Debit a c
    · obtain ⟨c,mc,g,h⟩:=ih m
      by_cases good:Debit a u ∧ c.p<u.p
      · refine ⟨u,List.mem_cons_self,good.1,?_⟩
        intro v mv p
        rcases List.mem_cons.mp mv with rfl|old
        · exact Nat.le_refl _
        have:=h _ old p;omega
      refine ⟨c,List.mem_cons_of_mem _ mc,g,?_⟩
      intro v mv p
      rcases List.mem_cons.mp mv with rfl|old
      · exact Nat.le_of_not_gt (fun e=>good ⟨p,e⟩)
      exact h _ old p
    obtain ⟨c,mc,g⟩:=ex
    have eq: c=u:=(List.mem_cons.mp mc).resolve_right (fun w=>m ⟨c,w,g⟩)
    subst u
    refine ⟨c,List.mem_cons_self,g,?_⟩
    intro v mv p
    have eq':v=c:=(List.mem_cons.mp mv).resolve_right (fun w=>m ⟨v,w,p⟩)
    rw [eq']; exact Nat.le_refl _

theorem Outlier.lower (o:Outlier l a) (r:Rates b f l) :
    26*b+42<total f l ∨
      (Discount b a (f a) ∧ ¬useful l a.z ∧ 25*b+59+f a≤total f l):=by
  have u:=o.up
  have hi:=r.high _ o.mem o.high u.x u.y
  by_cases lost:∃c∈l,Debit a c
  · left
    obtain ⟨c,_,g,cap⟩:=max_debit lost
    rcases hi with reg|disc
    · have T:CoversLoss a l (loss c.z c.p):=
        ⟨loss_nonneg _ _,fun _ m d=>d.cover g (cap _ m d)⟩
      have:=o.account r T
      have:=charge_pivot g.z g.big
      have:=g.ordinary u reg
      omega
    have T:CoversLoss a l (loss a.y 0):=
      ⟨loss_nonneg _ _,fun _ _ d=>d.from_parent u disc r.low⟩
    have:=o.account r T
    have q:=g.discount u disc r.low
    have:=charge_small q.2.1
    have:=disc.2.2
    omega
  have C:CoversLoss a l (fun _=>0):=⟨fun _=>Int.le_refl _,fun _ m h=>(lost ⟨_,m,h⟩).elim⟩
  have base:=o.account r C
  rw [show bill (fun _=>0)=0 by decide +kernel,Int.sub_zero] at base
  rcases hi with reg|disc
  · have:=u.base o.high reg
    exact .inl (by omega)
  by_cases used:useful l a.z
  · obtain ⟨c,m,h⟩:=used
    have:= (o.read m h).discount u r.low (disc.form u) disc.2.1
    have:=disc.2.2
    exact .inl (by omega)
  exact .inr ⟨disc,used,base⟩

#print axioms Outlier.lower
end LP.Wide
