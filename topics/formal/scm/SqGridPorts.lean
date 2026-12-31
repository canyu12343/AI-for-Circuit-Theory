import SqGridPortsBase

namespace Single.Square.Sparse
variable (G:Sparse) {u v p q x y:Nat}

def group (u:Nat) := [G.slot u 0,G.slot u 1,G.slot u 2]

theorem group_clean (hu:u<G.m) : (G.group u).Nodup:=by
  have d (p q:Nat) (hp:p<3) (hq:q<3) (ne:p≠q) : G.slot u p≠G.slot u q:=
    fun e=>ne (G.slot_inj hu hp hq e)
  simp [group,d 0 1 (by decide) (by decide) (by decide),
    d 0 2 (by decide) (by decide) (by decide),d 1 2 (by decide) (by decide) (by decide)]

theorem port_mem (hp:p<3) : G.slot u p∈G.group u:=by
  rcases (show p=0 ∨ p=1 ∨ p=2 by omega) with rfl|rfl|rfl <;>simp [group]

theorem member_port (m:x∈G.group u) : ∃p,p<3 ∧ G.slot u p=x:=by
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  exact ⟨2,by decide,rfl⟩

theorem common (hu:u<G.m) (hv:v<G.m) (ne:u≠v)
    (mu:x∈G.group u) (mv:x∈G.group v) :
    G.Adj u v ∧ x=G.slot u (G.port u v):=by
  obtain ⟨p,hp,a⟩:=G.member_port mu
  obtain ⟨q,hq,b⟩:=G.member_port mv
  rcases G.slot_collision hu hp hv hq (a.trans b.symm) with ⟨h,_⟩|⟨_,_,edge,f,_⟩
  · exact (ne h).elim
  exact ⟨edge,a.symm.trans (congrArg (G.slot u) f)⟩

/-- Allocate three names per vertex. Each shared edge uses the name of
    the smaller endpoint. Names that become redundant remain ordinary
    padding slots. No equation for the number of graph edges is needed. -/
def web : Web where
  m := G.m
  s := 2^G.depth-G.m
  a := fun u=>G.slot u 0
  b := fun u=>G.slot u 1
  c := fun u=>G.slot u 2
  proper := by
    intro u hu
    have h:=G.depth_bounds.1
    have bound (p:Nat) (hp:p<3) : G.slot u p<2^G.depth-G.m:=by
      have:=G.numbered hu hp;omega
    exact ⟨bound 0 (by decide),bound 1 (by decide),bound 2 (by decide),G.group_clean hu⟩
  linear := by
    intro u hu v hv ne x xu xv y yu yv
    exact (G.common hu hv ne xu xv).2.trans (G.common hu hv ne yu yv).2.symm

theorem web_size : G.web.s+G.web.m=2^G.depth:=by
  change 2^G.depth-G.m+G.m=2^G.depth
  have:=G.depth_bounds.1
  omega

theorem web_pos : 0<G.web.s+G.web.m:=by rw [G.web_size];exact Nat.two_pow_pos _

/-- For distinct vertices intersection of triples is exactly adjacency.
    Both sides exclude loops. -/
theorem adj_iff (hu:u<G.m) (hv:v<G.m) : G.web.Adj u v ↔ G.Adj u v:=by
  constructor
  · rintro ⟨ne,x,xu,xv⟩
    exact (G.common hu hv ne xu xv).1
  intro a
  have b:G.Adj v u:=G.symm _ hu _ hv a
  have ne:u≠v:=by intro e;subst v;exact G.loopless _ hu a
  refine ⟨ne,G.slot u (G.port u v),G.port_mem (G.port_bound hu a),?_⟩
  rw [G.edge_slot hu hv a]
  exact G.port_mem (G.port_bound hv b)

theorem web_free (h:G.Free) : G.web.Free:=by
  intro u hu v hv w hw r hr uv uw ur vw vr wr
  exact h _ hu _ hv _ hw _ hr ((G.adj_iff hu hv).mp uv)
    ((G.adj_iff hu hw).mp uw) ((G.adj_iff hu hr).mp ur)
    ((G.adj_iff hv hw).mp vw) ((G.adj_iff hv hr).mp vr) ((G.adj_iff hw hr).mp wr)

theorem realize (h:G.Free) :
    ∃t:List Nat,∃F:Nat→List Nat,G.web.Realized t F:=
  G.web.realize G.web_pos (G.web_free h)

theorem realize_graph (h:G.Free) :
    ∃t:List Nat,∃F:Nat→List Nat,G.web.Realized t F ∧ t.length=2^G.depth ∧
      4*G.m≤t.length ∧ t.length<8*G.m ∧
      ∀u,u<G.m→∀v,v<G.m→u≠v→(G.Adj u v ↔ ∃x,x∈F u ∧ x∈F v):=by
  obtain ⟨t,F,r⟩:=G.realize h
  have len:=r.len.trans G.web_size
  obtain ⟨le,lt⟩:=G.depth_bounds
  exact ⟨t,F,r,len,by omega,by omega,
    fun _ hu _ hv ne=>(G.adj_iff hu hv).symm.trans (r.overlap _ hu _ hv ne)⟩

#print axioms adj_iff
#print axioms web_free
#print axioms realize_graph
end Single.Square.Sparse
