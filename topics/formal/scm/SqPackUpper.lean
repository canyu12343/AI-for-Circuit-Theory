import SqPackLower
namespace Single.Square.Web
open Plus
variable {W : Web} {F : Nat → List Nat} {t vs : List Nat} {k : Nat}

theorem quartet {a b c d : Nat} (e : a+b=c+d) :
    ∃ (x y j : Nat), (expand [⟨x,j⟩,⟨y,j⟩]).Perm [a,b,c,d] := by
  rcases Nat.le_total a c with h | h
  · refine ⟨a,d,c-a,?_⟩
    change [a,a+(c-a),d,d+(c-a)].Perm [a,b,c,d]
    rw [Nat.add_sub_of_le h,show d+(c-a)=b by omega]
    exact List.Perm.cons a (List.perm_middle (l₁:=[c,d]) (l₂:=[]) (a:=b))
  · refine ⟨c,b,a-c,?_⟩
    change [c,c+(a-c),b,b+(a-c)].Perm [a,b,c,d]
    rw [Nat.add_sub_of_le h,show b+(a-c)=d by omega]
    exact (List.perm_middle (l₁:=[a,b]) (l₂:=[d]) (a:=c)).symm

theorem Realized.spread (R : W.Realized t F) (ind : W.Independent vs) :
    (vs.flatMap F).Nodup ∧ vs.flatMap F ⊆ t := by
  induction vs with
  | nil => exact ⟨List.nodup_nil,by simp⟩
  | cons v vs ih =>
    obtain ⟨hv,h⟩ := List.forall_mem_cons.mp ind.1
    obtain ⟨p,g⟩ := List.pairwise_cons.mp ind.2
    obtain ⟨nd,sub⟩ := ih ⟨h,g⟩
    obtain ⟨_,d,a⟩ := R.four hv
    rw [List.flatMap_cons]
    constructor
    · refine union_unique ?_ d nd
      intro i m k
      obtain ⟨w,mw,wk⟩ := List.mem_flatMap.mp k
      exact (p w mw).2 ((R.overlap v hv w (h w mw) (p w mw).1).mpr ⟨i,m,wk⟩)
    intro i m
    rcases List.mem_append.mp m with m|m
    · exact a m
    exact sub m

theorem Realized.pairs (R : W.Realized t F) (a : ∀ v ∈ vs, v < W.m) :
    ∃ (p : List Seed) (g : List Nat), p.length = 2*vs.length ∧ g.length = vs.length ∧
      (∀ s ∈ p, s.gap ∈ g) ∧ (expand p).Perm (vs.flatMap F) := by
  induction vs with
  | nil => exact ⟨[],[],rfl,rfl,by simp,List.Perm.refl _⟩
  | cons v vs ih =>
    obtain ⟨hv,h⟩ := List.forall_mem_cons.mp a
    obtain ⟨a,b,c,d,e,s,_⟩ := R.block v hv
    obtain ⟨x,y,j,z⟩ := quartet s
    obtain ⟨p,g,l,r,u,w⟩ := ih h
    refine ⟨⟨x,j⟩::⟨y,j⟩::p,j::g,?_,?_,?_,?_⟩
    · simp only [List.length_cons];omega
    · simp [r]
    · intro s m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (u s m)
    · rw [List.flatMap_cons,e]
      exact z.append w

theorem Realized.ceiling (R : W.Realized t F) (sz : t.length = 2^(k+1))
    (ind : W.Independent vs) :
    ∃ n, t.length = 1+n+vs.length ∧ Builds t (k+1) n := by
  obtain ⟨p,g,l,r,u,w⟩ := R.pairs ind.1
  obtain ⟨nd,sub⟩ := R.spread ind
  obtain ⟨z,f⟩ := remove_many (w.symm.nodup nd) (List.Subset.trans w.subset sub)
  have lp := f.length_eq
  rw [List.length_append,expand_len] at lp
  have pair : z.length = 2*(2^k-p.length) := by
    rw [Nat.pow_succ] at sz
    omega
  obtain ⟨q,eq⟩ := pair_rest pair
  have rep : t.Perm (expand (p++q)) := by
    rw [expand,List.flatMap_append]
    exact f.trans (eq.append_left _)
  let gaps := g ++ q.map Seed.gap
  have avail : ∀ s ∈ p++q, s.gap ∈ gaps := by
    intro s m
    rcases List.mem_append.mp m with a | a
    · exact List.mem_append_left _ (u _ a)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨s,a,rfl⟩)
  obtain ⟨n,b,out⟩ := assemble R.zero sz rep avail
  have len := rep.length_eq
  rw [expand_len,List.length_append] at len
  simp only [gaps,List.length_append,List.length_map] at b
  exact ⟨n,by omega,out⟩

#print axioms Realized.ceiling
end Single.Square.Web
