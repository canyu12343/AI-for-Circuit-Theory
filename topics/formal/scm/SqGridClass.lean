import SqGridLaw
namespace Single.Square.Web
open Atom
variable {W:Web} {x y z t:Atom} {i j k r p:Nat}

/-- A relation involving four different added points forces a 4-clique. -/
theorem Clash.clique (h:W.Clash (tip i) (tip j) (tip k) (tip r)) (free:W.Free) :
    False:=by
  have a:=h.guardFront
  have b:=h.guard (i:=j) (by simp)
  have c:=h.guard (i:=k) (by simp)
  have nd:=a.1
  simp at nd
  exact free i (W.tip_mem.mp h.hx) j (W.tip_mem.mp h.hy)
    k (W.tip_mem.mp h.hz) r (W.tip_mem.mp h.ht)
    (a.link (by simp) nd.1.1) (a.link (by simp) nd.1.2.1) (a.link (by simp) nd.1.2.2)
    (b.link (by simp) nd.2.1.1) (b.link (by simp) nd.2.1.2) (c.link (by simp) nd.2.2)

theorem Clash.slot_exists (h:W.Clash x y z t) (free:W.Free) : ∃p,slot p∈[x,y,z,t]:=by
  cases x with
  | slot p=>exact ⟨p,by simp⟩
  | tip i=>
    cases y with
    | slot p=>exact ⟨p,by simp⟩
    | tip j=>
      cases z with
      | slot p=>exact ⟨p,by simp⟩
      | tip k=>
        cases t with
        | slot p=>exact ⟨p,by simp⟩
        | tip r=>exact (h.clique free).elim

theorem Clash.block_all (h:W.Clash x y z t) (free:W.Free) :
    ∃i,i<W.m ∧ [x,y,z,t].Nodup ∧ [x,y,z,t]⊆W.block i:=by
  obtain ⟨i,mi⟩:=h.tip_exists
  obtain ⟨p,mp⟩:=h.slot_exists free
  have g:=h.guard mi
  refine ⟨i,W.tip_mem.mp (h.valid mi),g.1,?_⟩
  intro q mq
  cases q with
  | slot s=>exact W.slot_block.mpr (g.singleton mq)
  | tip j=>exact W.tip_block.mpr (g.only_tip (h.guard mq) mp mq)

/-- Coefficientwise geometric classification, including repeated entries. -/
theorem classify (free:W.Free) (hx:x∈W.atoms) (hy:y∈W.atoms)
    (hz:z∈W.atoms) (ht:t∈W.atoms) (eq:W.Equal x y z t) :
    (x=z ∧ y=t) ∨ (x=t ∧ y=z) ∨
      ∃i,i<W.m ∧ [x,y,z,t].Nodup ∧ [x,y,z,t]⊆W.block i:=by
  by_cases xz:x=z
  · subst z
    exact .inl ⟨rfl,W.distinct hy ht (fun p hp=>by have:=eq _ hp;omega)⟩
  by_cases xt:x=t
  · subst t
    exact .inr (.inl ⟨rfl,W.distinct hy hz (fun p hp=>by have:=eq _ hp;omega)⟩)
  have yz:y≠z:=by
    intro same
    subst z
    exact xt (W.distinct hx ht (fun p hp=>by have:=eq _ hp;omega))
  have yt:y≠t:=by
    intro same
    subst t
    exact xz (W.distinct hx hz (fun p hp=>by have:=eq _ hp;omega))
  exact .inr (.inr (Clash.block_all ⟨hx,hy,hz,ht,eq,xz,xt,yz,yt⟩ free))

#print axioms Clash.clique
#print axioms classify
end Single.Square.Web
