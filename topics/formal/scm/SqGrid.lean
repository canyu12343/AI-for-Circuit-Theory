import SqGridCodes

namespace Single.Square.Web
open Atom
variable {W:Web} {g:Atom→Nat} {l r:List Atom} {x y z t:Atom} {i j:Nat}

theorem Code.clean_map (h:W.Code g) (sub:l⊆W.atoms) (nd:l.Nodup) :
    (l.map g).Nodup:=by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun mx my ne eq=>ne (h.inj (sub mx) (sub my) eq)) nd

theorem map_sub (sub:l⊆r) (g:Atom→Nat) : l.map g⊆r.map g:=by
  intro b m
  obtain ⟨a,ma,rfl⟩:=List.mem_map.mp m
  exact List.mem_map.mpr ⟨a,sub ma,rfl⟩

theorem Code.decode (h:W.Code g) (hi:i<W.m) (mx:x∈W.atoms)
    (m:g x∈(W.block i).map g) : x∈W.block i:=by
  obtain ⟨y,my,eq⟩:=List.mem_map.mp m
  exact h.inj (W.block_sub hi my) mx eq ▸ my

theorem Code.realized (h:W.Code g) (free:W.Free) :
    W.Realized (W.atoms.map g) (fun v=>(W.block v).map g):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.length_map,W.atom_count]
  · exact List.mem_map.mpr h.zero
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun mx my ne=>h.gap _ mx _ my ne) W.clean
  · intro a m
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp m
    rw [List.length_map]
    exact h.small _ mx
  · intro v hv
    exact ⟨g (slot (W.a v)),g (slot (W.b v)),g (slot (W.c v)),g (tip v),
      rfl,h.sum v hv,h.clean_map (W.block_sub hv) (W.block_clean hv),
      map_sub (W.block_sub hv) g⟩
  · intro a ma b mb c mc d md eq
    obtain ⟨x,mx,rfl⟩:=List.mem_map.mp ma
    obtain ⟨y,my,rfl⟩:=List.mem_map.mp mb
    obtain ⟨z,mz,rfl⟩:=List.mem_map.mp mc
    obtain ⟨t,mt,rfl⟩:=List.mem_map.mp md
    rcases classify free mx my mz mt (h.reflect _ mx _ my _ mz _ mt eq) with
      ⟨xz,yt⟩|⟨xt,yz⟩|⟨v,hv,nd,sub⟩
    · exact .inl ⟨congrArg g xz,congrArg g yt⟩
    · exact .inr (.inl ⟨congrArg g xt,congrArg g yz⟩)
    exact .inr (.inr ⟨v,hv,h.clean_map (sub.trans (W.block_sub hv)) nd,map_sub sub g⟩)
  · intro i hi j hj ne a ai aj b bi bj
    obtain ⟨x,xi,rfl⟩:=List.mem_map.mp ai
    obtain ⟨y,yi,rfl⟩:=List.mem_map.mp bi
    exact congrArg g (W.block_linear hi hj ne xi (h.decode hj (W.block_sub hi xi) aj)
      yi (h.decode hj (W.block_sub hi yi) bj))
  intro i hi j hj ne
  rw [W.block_overlap ne]
  constructor
  · rintro ⟨x,xi,xj⟩
    exact ⟨g x,List.mem_map.mpr ⟨x,xi,rfl⟩,List.mem_map.mpr ⟨x,xj,rfl⟩⟩
  rintro ⟨a,ai,aj⟩
  obtain ⟨x,xi,rfl⟩:=List.mem_map.mp ai
  exact ⟨x,xi,h.decode hj (W.block_sub hi xi) aj⟩

/-- A bounded, non-adjacent exponent set with precisely the desired
    non-trivial additive quadruples and the prescribed intersection graph. -/
theorem realize (W:Web) (pos:0<W.s+W.m) (free:W.Free) :
    ∃t:List Nat,∃F:Nat→List Nat,W.Realized t F:=by
  obtain ⟨_,gen⟩:=W.generic
  obtain ⟨g,code⟩:=gen.code pos
  exact ⟨_,_,code.realized free⟩

#print axioms Code.realized
#print axioms realize
end Single.Square.Web
