import GcRemote
namespace Fixed.Tri
open Low Ratios
variable {m i x y j k a b n w : Nat}

theorem ordinary (hi : i<m) (l : Away m n w) (p : 0<x) (s : x≤B₀ m)
    (r : j∈w::zone m i n) (t : j+x∈w::zone m i n) :
    Inc (zone m i n) j x := by
  rcases List.mem_cons.mp r with h|h <;> rcases List.mem_cons.mp t with g|g
  · omega
  · have := far_pair hi l g;omega
  · have := far_pair hi l h;omega
  exact ⟨h,g,p⟩

theorem clash (hi : i<m) (l : Away m n w)
    (nd : (Four j x k x).Nodup) (sub : Four j x k x ⊆ w::zone m i n) : False := by
  have a : j∈w::zone m i n := sub (by simp [Four])
  have b : j+x∈w::zone m i n := sub (by simp [Four])
  have c : k∈w::zone m i n := sub (by simp [Four])
  have d : k+x∈w::zone m i n := sub (by simp [Four])
  simp [Four] at nd
  have u : 0<x := by omega
  have s : x≤B₀ m := by
    by_cases e : j=w ∨ j+x=w
    · have ck : k∈zone m i n := (List.mem_cons.mp c).resolve_left (by omega)
      have dk : k+x∈zone m i n := (List.mem_cons.mp d).resolve_left (by omega)
      have := distance hi ck;have := distance hi dk;omega
    have aj := (List.mem_cons.mp a).resolve_left (by omega)
    have bj := (List.mem_cons.mp b).resolve_left (by omega)
    have := distance hi aj;have := distance hi bj;omega
  have := zone_uni i n m (ordinary hi l u s a b) (ordinary hi l u s c d)
  omega

theorem impossible_test (hi : i<m) (e : Eight (P i) x x a b) (big : 3*B₀ m<b) :
    False := by
  obtain ⟨j,k,p,q,w,n,l,v,r⟩ := distant hi e (.inr big)
  obtain ⟨nd,s⟩ := removeOne hi l r v
  exact clash hi l nd s

theorem assign_link {N : Net} (g : N.Run Gate m) (ok : N.Has m) (hi : i<m) :
    ∃ j<m, P i=N.Z j := by
  have a:= first g ok
  rcases g.high (ok.2.1 i hi) with ⟨t,ht,z⟩|t|⟨j,hj,z⟩|q
  · exact (a.clear _ ht _ hi z.symm).elim
  · exact t
  · obtain ⟨k,hk,f⟩ := a.names.2.2.2 j hj
    obtain ⟨x,u⟩ := one_gap (g.single hj)
    obtain ⟨y,v⟩ := one_gap (g.newX (j/2) (by omega))
    have q := g.edge hj
    have p := expand q.1 q.2.1 q.2.2 u u v (F_width f)
    rw [←z] at p
    have := tag_order hk hk
    exact (impossible_test hi p (by omega)).elim
  exact (notShort (link_sp i).far (by simp [link]) (v:=P i) rfl q).elim

end Fixed.Tri
