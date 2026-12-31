import SqGrid

namespace Single.Square

/-- A finite loopless undirected graph supplied by short adjacency lists.
    Valid vertices are 0 through m−1. Extra list entries outside that range
    are ignored. Repeated entries do not create extra edges. -/
structure Sparse where
  m : Nat
  nonempty : 1≤m
  neighbors : Nat→List Nat
  degree : ∀u,u<m → (neighbors u).length≤3
  loopless : ∀u,u<m → u∉neighbors u
  symm : ∀u,u<m → ∀v,v<m → v∈neighbors u → u∈neighbors v

namespace Sparse
variable (G:Sparse) {u v w p q r:Nat}

def Adj (u v:Nat) := v∈G.neighbors u

def Free :=
  ∀u,u<G.m → ∀v,v<G.m → ∀w,w<G.m → ∀r,r<G.m →
    G.Adj u v → G.Adj u w → G.Adj u r →
    G.Adj v w → G.Adj v r → G.Adj w r → False

def depth := (4*G.m-1).log2+1

theorem depth_bounds : 4*G.m≤2^G.depth ∧ 2^G.depth<8*G.m:=by
  have:=G.nonempty
  have:=Nat.lt_log2_self (n:=4*G.m-1)
  have:=Nat.log2_self_le (by omega:4*G.m-1≠0)
  unfold depth
  rw [Nat.pow_succ] at *
  omega

def port (u v:Nat) := (G.neighbors u).idxOf v

theorem port_bound (hu:u<G.m) (a:G.Adj u v) : G.port u v<3:=
  Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr a) (G.degree _ hu)

theorem port_distinct (v0:G.Adj u v) (w0:G.Adj u w) (eq:G.port u v=G.port u w) :
    v=w:=by
  have vi:=List.idxOf_lt_length_iff.mpr v0
  have wi:=List.idxOf_lt_length_iff.mpr w0
  unfold port at eq
  have e:=congrArg (fun i=>(G.neighbors u)[i]?) eq
  simp only [List.getElem?_eq_getElem vi,List.getElem?_eq_getElem wi,
    List.getElem_idxOf,Option.some.injEq] at e
  exact e

/-- The first occurrence of a neighbor is its port. An occupied port
    follows its edge to a smaller neighbor, if there is one. -/
def route (u p:Nat) : Option Nat:=
  (G.neighbors u).find? fun v=>decide (v<u ∧ G.port u v=p)

theorem route_spec (h:G.route u p=some v) :
    G.Adj u v ∧ v<u ∧ G.port u v=p:=
  by
    have e:=List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true e⟩

theorem route_small (h:G.Adj u v) (sm:u<v) : G.route u (G.port u v)=none:=by
  apply List.find?_eq_none.mpr
  intro w mw hit
  obtain ⟨lt,eq⟩:=of_decide_eq_true hit
  have:=G.port_distinct mw h eq
  omega

theorem route_large (h:G.Adj u v) (lt:v<u) : G.route u (G.port u v)=some v:=by
  cases e:G.route u (G.port u v) with
  | none=>
    have miss:=List.find?_eq_none.mp e v h
    exact (miss (decide_eq_true ⟨lt,rfl⟩)).elim
  | some w=>
    obtain ⟨a,_,eq⟩:=G.route_spec e
    exact congrArg some (G.port_distinct a h eq)

def RelatedPort (u p v q:Nat) :=
  (u=v ∧ p=q) ∨
    (u<G.m ∧ v<G.m ∧ G.Adj u v ∧ p=G.port u v ∧ q=G.port v u)

theorem related_flip (h:G.RelatedPort u p v q) : G.RelatedPort v q u p:=by
  rcases h with ⟨rfl,rfl⟩|⟨hu,hv,a,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨hv,hu,G.symm _ hu _ hv a,rfl,rfl⟩

theorem related_trans (a:G.RelatedPort u p v q) (b:G.RelatedPort v q w r) :
    G.RelatedPort u p w r:=by
  rcases a with ⟨rfl,rfl⟩|⟨hu,hv,uv,rfl,rfl⟩
  · exact b
  rcases b with ⟨rfl,e⟩|⟨_,_,vw,eq,rfl⟩
  · exact .inr ⟨hu,hv,uv,rfl,e.symm⟩
  have uw:=G.port_distinct (G.symm _ hu _ hv uv) vw eq
  subst w
  exact .inl ⟨rfl,rfl⟩

def owner (u p:Nat) : Nat × Nat:=
  match G.route u p with
  | none=>(u,p)
  | some v=>(v,G.port v u)

def slot (u p:Nat) := 3*(G.owner u p).1+(G.owner u p).2

theorem owner_ok (hu:u<G.m) (hp:p<3) :
    (G.owner u p).1<G.m ∧ (G.owner u p).2<3 ∧
      G.RelatedPort u p (G.owner u p).1 (G.owner u p).2:=by
  rw [owner]
  split
  · exact ⟨hu,hp,.inl ⟨rfl,rfl⟩⟩
  next v e=>
    obtain ⟨a,lt,eq⟩:=G.route_spec e
    have hv:=Nat.lt_trans lt hu
    exact ⟨hv,G.port_bound hv (G.symm _ hu _ hv a),.inr ⟨hu,hv,a,eq.symm,rfl⟩⟩

theorem numbered (hu:u<G.m) (hp:p<3) : G.slot u p<3*G.m:=by
  obtain ⟨a,b,_⟩:=G.owner_ok hu hp
  unfold slot
  omega

/-- The only possible collision is a real undirected edge. -/
theorem slot_collision (hu:u<G.m) (hp:p<3) (hv:v<G.m) (hq:q<3)
    (eq:G.slot u p=G.slot v q) : G.RelatedPort u p v q:=by
  obtain ⟨_,a,left⟩:=G.owner_ok hu hp
  obtain ⟨_,b,right⟩:=G.owner_ok hv hq
  unfold slot at eq
  have e:G.owner u p=G.owner v q:=Prod.ext (by omega) (by omega)
  rw [e] at left
  exact G.related_trans left (G.related_flip right)

theorem slot_inj (hu:u<G.m) (hp:p<3) (hq:q<3)
    (eq:G.slot u p=G.slot u q) : p=q:=by
  rcases G.slot_collision hu hp hu hq eq with ⟨_,h⟩|⟨_,_,loop,_⟩
  · exact h
  exact (G.loopless _ hu loop).elim

theorem edge_slot (hu:u<G.m) (hv:v<G.m) (a:G.Adj u v) :
    G.slot u (G.port u v)=G.slot v (G.port v u):=by
  have b:G.Adj v u:=G.symm _ hu _ hv a
  have ne:u≠v:=by intro e;subst v;exact G.loopless _ hu a
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · simp only [slot,owner,G.route_small a lt,G.route_large b lt]
  simp only [slot,owner,G.route_large a gt,G.route_small b gt]

#print axioms slot_collision
#print axioms edge_slot
end Sparse
end Single.Square
