import SqGridAtoms

namespace Single.Square.Web
open Atom

def Equal (W:Web) (x y z t:Atom):=
  ∀p,p<W.s → W.coeff x p+W.coeff y p=W.coeff z p+W.coeff t p

/-- An equal-sum relation after excluding cancellation across the equality. -/
structure Clash (W:Web) (x y z t:Atom) : Prop where
  hx : x∈W.atoms
  hy : y∈W.atoms
  hz : z∈W.atoms
  ht : t∈W.atoms
  eq : W.Equal x y z t
  xz : x≠z
  xt : x≠t
  yz : y≠z
  yt : y≠t

/-- Every partner of a tip must be the unique other contributor at some
    slot of that tip.  This property ignores ordering and the two signs. -/
def Guard (W:Web) (i:Nat) (l:List Atom) :=
  l.Nodup ∧ ∀y∈l,y≠tip i →
    ∃p,p∈W.triple i ∧ W.Has y p ∧
      ∀z∈l,z≠tip i → z≠y → ¬W.Has z p

variable {W:Web} {i j p:Nat} {x y z t:Atom} {l r:List Atom}

theorem Clash.swap (h:W.Clash x y z t) : W.Clash y x z t:=
  ⟨h.hy,h.hx,h.hz,h.ht,fun p m=>by rw [Int.add_comm,h.eq p m],
    h.yz,h.yt,h.xz,h.xt⟩

theorem Clash.flip (h:W.Clash x y z t) : W.Clash z t x y:=
  ⟨h.hz,h.ht,h.hx,h.hy,fun p m=>(h.eq p m).symm,
    Ne.symm h.xz,Ne.symm h.yz,Ne.symm h.xt,Ne.symm h.yt⟩

theorem Guard.reorder (h:W.Guard i l) (perm:l.Perm r) : W.Guard i r:=by
  refine ⟨perm.nodup h.1,?_⟩
  intro a ma na
  obtain ⟨p,m,hp,off⟩:=h.2 a (perm.symm.subset ma) na
  exact ⟨p,m,hp,fun z mz=>off z (perm.symm.subset mz)⟩

theorem Clash.guardFront (h:W.Clash (tip i) y z t) :
    W.Guard i [tip i,y,z,t]:=by
  have hi:=W.tip_mem.mp h.hx
  have live (p:Nat) (m:p∈W.triple i) : W.coeff (tip i) p≠0:=(W.active h.hx).mp m
  have ny:y≠tip i:=by
    obtain ⟨p,mp,nz,nt⟩:=W.miss hi h.hz h.ht (Ne.symm h.xz) (Ne.symm h.xt)
    have zeroZ:W.coeff z p=0:=Classical.byContradiction (fun ne=>nz ((W.active h.hz).mpr ne))
    have zeroT:W.coeff t p=0:=Classical.byContradiction (fun ne=>nt ((W.active h.ht).mpr ne))
    intro e
    have eq:=h.eq _ (W.triple_bound hi mp)
    rw [e] at eq
    have:=live p mp;omega
  have cover (p:Nat) (m:p∈W.triple i) : W.Has y p ∨ W.Has z p ∨ W.Has t p:=by
    rw [W.active h.hy,W.active h.hz,W.active h.ht]
    have:=h.eq _ (W.triple_bound hi m)
    have:=live p m
    omega
  obtain ⟨a,ma,az,at0⟩:=W.miss hi h.hz h.ht (Ne.symm h.xz) (Ne.symm h.xt)
  obtain ⟨b,mb,by0,bt⟩:=W.miss hi h.hy h.ht ny (Ne.symm h.xt)
  obtain ⟨c,mc,cy,cz⟩:=W.miss hi h.hy h.hz ny (Ne.symm h.xz)
  have ay:W.Has y a:=(cover a ma).resolve_right (fun u=>u.elim az at0)
  have bz:W.Has z b:=((cover b mb).resolve_left by0).resolve_right bt
  have ct:W.Has t c:=((cover c mc).resolve_left cy).resolve_left cz
  have zt:z≠t:=fun e=>bt (e ▸ bz)
  refine ⟨by simp [Ne.symm ny,h.xz,h.xt,h.yz,h.yt,zt],?_⟩
  intro u m nu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|rfl|rfl|rfl
  · exact (nu e).elim
  · refine ⟨a,ma,ay,?_⟩
    intro r mr nr notu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mr
    rcases mr with e|e|rfl|rfl
    · exact (nr e).elim
    · exact (notu e).elim
    · exact az
    exact at0
  · refine ⟨b,mb,bz,?_⟩
    intro r mr nr notu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mr
    rcases mr with e|rfl|e|rfl
    · exact (nr e).elim
    · exact by0
    · exact (notu e).elim
    exact bt
  refine ⟨c,mc,ct,?_⟩
  intro r mr nr notu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mr
  rcases mr with e|rfl|rfl|e
  · exact (nr e).elim
  · exact cy
  · exact cz
  exact (notu e).elim

theorem Clash.guard (h:W.Clash x y z t) (m:tip i∈[x,y,z,t]) :
    W.Guard i [x,y,z,t]:=by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e|e|e
  · subst x;exact h.guardFront
  · subst y;exact h.swap.guardFront.reorder (List.Perm.swap _ _ _)
  · subst z
    exact h.flip.guardFront.reorder
      (List.perm_append_comm (l₁:=[tip i,t]) (l₂:=[x,y]))
  subst t
  exact h.flip.swap.guardFront.reorder
    ((List.Perm.swap _ _ _).trans (List.perm_append_comm (l₁:=[z,tip i]) (l₂:=[x,y])))

theorem Clash.valid (h:W.Clash x y z t) : [x,y,z,t]⊆W.atoms:=by
  simp [h.hx,h.hy,h.hz,h.ht]

theorem Clash.tip_exists (h:W.Clash x y z t) : ∃i,tip i∈[x,y,z,t]:=by
  cases x with
  | tip i=>exact ⟨i,by simp⟩
  | slot a=>
    cases y with
    | tip i=>exact ⟨i,by simp⟩
    | slot b=>
      cases z with
      | tip i=>exact ⟨i,by simp⟩
      | slot c=>
        cases t with
        | tip i=>exact ⟨i,by simp⟩
        | slot d=>
          have ac:a≠c:=fun e=>h.xz (congrArg slot e)
          have ad:a≠d:=fun e=>h.xt (congrArg slot e)
          have eq:=h.eq a (W.slot_mem.mp h.hx)
          simp [coeff,Avoid.unit,Ne.symm ac,Ne.symm ad] at eq
          split at eq <;>omega

/-- In a mixed relation a singleton slot cannot be exclusive to two
    distinct tips. -/
theorem Guard.singleton (g:W.Guard i l) (m:slot p∈l) : p∈W.triple i:=by
  obtain ⟨q,mq,hq,_⟩:=g.2 _ m (by simp)
  exact (show q=p from hq) ▸ mq

theorem Guard.only_tip (g:W.Guard i l) (k:W.Guard j l)
    (m:slot p∈l) (tj:tip j∈l) : j=i:=by
  obtain ⟨q,mq,hq,off⟩:=g.2 _ m (by simp)
  have e:q=p:=hq
  subst q
  apply Classical.byContradiction;intro ne
  exact off _ tj (fun h=>ne (Atom.tip.inj h)) (by simp) (k.singleton m)

theorem Guard.link (g:W.Guard i l) (tj:tip j∈l) (ne:i≠j) : W.Adj i j:=by
  obtain ⟨p,mem,has,_⟩:=g.2 _ tj (fun h=>ne (Atom.tip.inj h.symm))
  exact ⟨ne,p,mem,has⟩

#print axioms Clash.guard
#print axioms Guard.only_tip
end Single.Square.Web
