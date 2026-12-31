import RatThirdMatrix

/-!
Reject the three exceptional pairs using the positive chart f=1. The only
quadratic with a common complex root left by the two scalar equations is
z²+3z+3, strictly positive for rational (or real) z.
-/

namespace RootThree.Unrestricted

theorem no_left {s : Rat} (hs : s=1 ∨ s= -1) :
    ¬ Possible 3 (s-1) (-s-1) (s-3) (1-s) (3-s) (1-s) := by
  intro h
  rcases h with ⟨z,u,v⟩|⟨z,u,v⟩ <;> rcases hs with rfl|rfl <;> grind only

theorem no_right {s : Rat} (hs : s=1 ∨ s= -1) :
    ¬ Possible 3 (3-s) (1-s) (s-3) (1-s) (s-1) (-1-s) := by
  intro h
  rcases h with ⟨z,u,v⟩|⟨z,u,v⟩ <;> rcases hs with rfl|rfl <;> grind only

theorem no_pair {s : Rat} (hs : s=1 ∨ s= -1) :
    ¬ Possible third (1-s*third) (1-s) (1-(2+s)*third) (1+s)
      (1-s*third) (s-1) := by
  intro h
  have e := third_mul
  rcases h with ⟨z,u,v⟩|⟨z,u,v⟩
  · rcases hs with rfl|rfl <;> grind only
  · rcases hs with rfl|rfl
    · have t : z*z+3*z+3=0 := by grind only
      have n := square_nonnegative (2*z+3)
      grind only
    · grind only

variable {f g h k : Mon} {v : Seq} {s : Rat}

theorem reject_left (p : Vanishes f g h k) (cf : Chart f v)
    (ng : g.r ≠ 0) (nk : k.r ≠ 0) (away : ¬f.s ∣ k.s)
    (sq : Along f 1 (k*k) 3) (scalar : Along f 1 h s) (sgn : s=1 ∨ s= -1) :
    False := by
  have kk := sq.as_scalar cf
  rw [Mon.act_mul] at kk
  have hs := scalar.as_scalar cf
  have hk : h.act (k.act v)=Mon.scale s (k.act v) := by
    rw [act_comm,hs,Mon.act_scale]
  have q : Quadratic g v (k.act v) (s-1) (-s-1) (s-3) (1-s) (3-s) (1-s) := by
    intro i
    have z := positive_expansion p cf i
    simp only [hs,hk,kk,Mon.act_scale] at z
    simp only [Mon.scale] at z
    rcases sgn with rfl|rfl <;> grind only
  exact no_left sgn (q.possible cf nk ng away sq (by grind only))

theorem reject_right (p : Vanishes f g h k) (cf : Chart f v)
    (ng : g.r ≠ 0) (nh : h.r ≠ 0) (away : ¬f.s ∣ h.s)
    (sq : Along f 1 (h*h) 3) (scalar : Along f 1 k s) (sgn : s=1 ∨ s= -1) :
    False := by
  have hh := sq.as_scalar cf
  rw [Mon.act_mul] at hh
  have ks := scalar.as_scalar cf
  have q : Quadratic g v (h.act v) (3-s) (1-s) (s-3) (1-s) (s-1) (-1-s) := by
    intro i
    have z := positive_expansion p cf i
    simp only [ks,hh,Mon.act_scale] at z
    simp only [Mon.scale] at z
    rcases sgn with rfl|rfl <;> grind only
  exact no_right sgn (q.possible cf nh ng away sq (by grind only))

theorem reject_pair (p : Vanishes f g h k) (cf : Chart f v)
    (ng : g.r ≠ 0) (nh : h.r ≠ 0) (away : ¬f.s ∣ h.s)
    (sq : Along f 1 (h*h) third) (pair : Along f h k s) (sgn : s=1 ∨ s= -1) :
    False := by
  have hh := sq.as_scalar cf
  rw [Mon.act_mul] at hh
  have ks := pair.acts cf
  have kh : k.act (h.act v)=Mon.scale s (Mon.scale third v) := by
    rw [act_comm,ks,Mon.act_scale,hh]
  have q : Quadratic g v (h.act v) (1-s*third) (1-s) (1-(2+s)*third) (1+s)
      (1-s*third) (s-1) := by
    intro i
    have z := positive_expansion p cf i
    simp only [ks,hh,kh,Mon.act_scale] at z
    simp only [Mon.scale] at z
    rcases sgn with rfl|rfl <;> grind only
  have lin : 1-(2+s)*third≠0 ∨ 1+s≠0 := by
    have := third_mul
    grind only
  exact no_pair sgn (q.possible cf nh ng away sq lin)

theorem powers (p : Vanishes f g h k)
    (nf : f.r≠0) (ng : g.r≠0) (nh : h.r≠0) (nk : k.r≠0)
    (a : f.s%3≠0) : PowerOfNeg f h ∧ PowerOfNeg f k := by
  have z := disc_vanish p nf ng a
  have pos := positive_chart (f:=f) nf (by omega)
  have neg := negative_chart (f:=f) nf (by omega)
  by_cases u : f.s ∣ h.s
  · by_cases w : f.s ∣ k.s
    · exact regular neg z u w
    have half := (half_class a nk (disc_swap z) w).1
    obtain ⟨q,t⟩ := half_scalar neg nf nk (disc_swap z) w half u
    rcases t with h'|h'
    · exact False.elim (reject_left p pos ng nk w q h' (.inl rfl))
    · exact False.elim (reject_left p pos ng nk w q h' (.inr rfl))
  obtain ⟨half, r|r⟩ := half_class a nh z u
  · obtain ⟨q,t⟩ := half_scalar neg nf nh z u half r
    rcases t with k'|k'
    · exact False.elim (reject_right p pos ng nh u q k' (.inl rfl))
    · exact False.elim (reject_right p pos ng nh u q k' (.inr rfl))
  · obtain ⟨q,t⟩ := half_pair neg nf nh z u half r
    rcases t with k'|k'
    · exact False.elim (reject_pair p pos ng nh u q k' (.inl rfl))
    · exact False.elim (reject_pair p pos ng nh u q k' (.inr rfl))

end RootThree.Unrestricted

#print axioms RootThree.Unrestricted.powers
