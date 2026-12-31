import Signed
/- Potentials on a graph with three vertices. The relation is symmetric under
edge reversal with sign change. It may have loops, parallel edges, absent
vertices and several components. -/
namespace Safe.Block

inductive Group where
  | root
  | left
  | right
open Group

theorem potentials (E : Group → Group → Int → Prop)
    (rev : ∀ {a b u}, E a b u → E b a (-u))
    (same : ∀ {a b u v}, E a b u → E a b v → u=v)
    (tri : ∀ {u v w}, E root left u → E left right v → E root right w → u+v=w) :
    ∃ δ : Group → Int, δ root=0 ∧ ∀ a b u, E a b u → δ b - δ a=u := by
  have self : ∀ {a u}, E a a u → u=0 := by
    intro a u h
    have := same h (rev h)
    omega
  have pick (a b : Group) : ∃ t, ∀ u, E a b u → u=t := by
    by_cases h : ∃ t, E a b t
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,fun _ hu => same hu ht⟩
    exact ⟨0,fun u hu => (h ⟨u,hu⟩).elim⟩
  suffices h : ∃ y z : Int, (∀ u, E root left u → u=y) ∧
      (∀ v, E root right v → v=z) ∧ (∀ t, E left right t → t=z-y) by
    obtain ⟨y,z,hy,hz,ht⟩ := h
    refine ⟨fun a => match a with | root => 0 | left => y | right => z,rfl,?_⟩
    intro a b u e
    cases a <;> cases b
    · have := self e;simp;omega
    · have := hy _ e;simp;omega
    · have := hz _ e;simp;omega
    · have := hy _ (rev e);simp;omega
    · have := self e;simp;omega
    · exact (ht _ e).symm
    · have := hz _ (rev e);simp;omega
    · have := ht _ (rev e);simp;omega
    · have := self e;simp;omega
  obtain ⟨t,ht⟩ := pick left right
  by_cases l : ∃ u, E root left u
  · obtain ⟨u,hu⟩ := l
    by_cases r : ∃ v, E root right v
    · obtain ⟨v,hv⟩ := r
      refine ⟨u,v,fun _ h => same h hu,fun _ h => same h hv,?_⟩
      intro d hd
      have := tri hu hd hv
      omega
    refine ⟨u,u+t,fun _ h => same h hu,fun v hv => (r ⟨v,hv⟩).elim,?_⟩
    intro d hd
    have := ht d hd
    omega
  obtain ⟨v,hv⟩ := pick root right
  refine ⟨v-t,v,fun u hu => (l ⟨u,hu⟩).elim,hv,?_⟩
  intro d hd
  have := ht d hd
  omega

#print axioms potentials
end Safe.Block
