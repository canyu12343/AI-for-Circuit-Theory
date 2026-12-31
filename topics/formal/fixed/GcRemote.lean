import GcExpand
import GaPlace
namespace Fixed.Tri
open Low Ratios
variable {m i j x y g h a b n k f w : Nat}
variable {K L R : List Nat}

def zone (_m i n : Nat) := (link i).map (·+n)
def Away (m n w : Nat) := w+B₀ m<n ∨ n+2*B₀ m<w
theorem size₀ (m) : 70<B₀ m ∧ g₂<B₀ m := by unfold B₀ g₂ Q;omega

theorem distance (hi : i<m) (e : w∈zone m i n) :
    n≤w ∧ w<n+B₀ m := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp e
  have := link_span hi _ h;omega
theorem far_pair (hi : i<m) (a : Away m n w) (k : x∈zone m i n) :
    w+B₀ m<x ∨ x+B₀ m<w := by
  have := distance hi k
  unfold Away at a;omega

theorem zone_uni (i n m) : Unique (zone m i n) := by
  have L (t v : Nat) (q : Inc (zone m i n) t v) :
      ∃ j, t=j+n ∧ Inc (link i) j v := by
    obtain ⟨j,s,u⟩ := List.mem_map.mp q.1
    obtain ⟨k,f,g⟩ := List.mem_map.mp q.2.1
    exact ⟨j,u.symm,s,by rwa [show j+v=k by omega],q.2.2⟩
  intro x y z a b
  obtain ⟨i,rfl,p⟩ := L _ _ a
  obtain ⟨j,rfl,q⟩ := L _ _ b
  rw [link_unique _ p q]

theorem distant (hi : i<m) (e : Eight (P i) x y a b) (big : 3*B₀ m<a ∨ 3*B₀ m<b) :
    ∃ j k p q w n, Away m n w ∧ w∈Four p a q b ∧
      (Four j x k y++Four p a q b).Perm (w::w::zone m i n) := by
  obtain ⟨j,k,p,q,n,f⟩ := Eight.use (K:=link i) e (link_sp i).far rfl
  have ex : ∃ w∈Four p a q b, Away m n w := by
    simp only [Four,List.mem_cons,List.not_mem_nil,or_false,Away]
    by_cases u : p+B₀ m<n
    · exact ⟨p,.inl rfl,.inl u⟩
    by_cases v : q+B₀ m<n
    · exact ⟨q,.inr (.inr (.inl rfl)),.inl v⟩
    rcases big with h|h
    · exact ⟨p+a,.inr (.inl rfl),.inr (by omega)⟩
    exact ⟨q+b,.inr (.inr (.inr rfl)),.inr (by omega)⟩
  obtain ⟨w,z,c⟩ := ex
  refine ⟨_,_,_,_,w,n,c,z,f _ (List.mem_append_right _ z) ?_⟩
  intro t l
  have := link_span hi _ l
  have := size₀ m;unfold Away at c;omega

theorem distinct {K} (e : Far K) : K.Nodup :=
  e.imp (by intro i j h eq;omega)

theorem removeOne (hi : i<m) (a : Away m n w)
    (p : (L++R).Perm (w::w::zone m i n)) (r : w∈R) :
    L.Nodup ∧ L⊆w::zone m i n := by
  have ne : w∉zone m i n := fun h => by have := far_pair hi a h;omega
  have d := List.nodup_cons.mpr ⟨ne,distinct ((link_sp i).far.translate n)⟩
  have g : (R.erase w++L).Perm (w::zone m i n) :=
    ((((List.perm_cons_erase r).symm.append (List.Perm.refl L)).trans
      List.perm_append_comm).trans p).cons_inv
  have nd := d.perm g.symm
  exact ⟨(List.pairwise_append.mp nd).2.1,List.Subset.trans (List.subset_append_right _ _) g.subset⟩
end Fixed.Tri
