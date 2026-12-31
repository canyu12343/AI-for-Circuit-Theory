import USStar
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

open Safe.Dyad
variable {basis : List Int} {forced : List Event} {known : Int → Prop}
theorem seed_known (lay: Layout J a B C d basis forced)
    (has:y∈forced.map Prod.snd) (init:∀x∈basis,known x)
    (old:∀p∈forced,p.2=y→∀x∈p.1,known x) : known B ∨ known C ∨ known d := by
  rcases lay with ⟨b1,_⟩|⟨b1,_⟩|⟨_,_,_,_,e⟩
  · exact .inl (init _ (by simp [b1]))
  · exact .inl (init _ (by simp [b1]))
  rcases e with e|e|e|e|e <;> subst forced <;> simp at has old <;> grind

theorem Star.repair (h:Star J a B C d) (small:Small H J) (lt:1<H) :
    Handles M J H a B C d := by
  intro T _ _ ma mb mc md basis forced prior used lay hist
  obtain ⟨jb,jc,da⟩:=h
  refine ⟨J,1,small,⟨by decide,lt,one_odd⟩,?_⟩
  intro known _ init cl y goal old
  have kj : known J := by
    rcases lay with ⟨e,_⟩|⟨e,_⟩|⟨x,y,e,g,_⟩
    · exact cl _ _ _ (init C (by simp [e])) (init B (by simp [e]))
        (.inr (.inl rfl)) (rev jc).swap
    · exact cl _ _ _ (init B (by simp [e])) (init d (by simp [e]))
        (.inr (.inl rfl)) (rev jb).swap
    exact cl _ _ _ (init x (by simp [e])) (init y (by simp [e])) (.inr (.inl rfl)) g
  rcases goal with fixed|⟨x,extra⟩
  · have seed := seed_known lay fixed init (by
      intro p hp hy x hx
      rw [←hy] at old
      exact old _ ((hist.fixed _ hp).2 _ hx).2)
    have kb : known B := by
      rcases seed with v|v|v
      · exact v
      · exact cl _ _ _ kj v (.inl mb) jc
      exact cl _ _ _ kj v (.inl mb) (gate_pivot jb).swap
    have kd := cl _ _ _ kj kb (.inl md) jb
    have kc := cl _ _ _ kj kb (.inl mc) (gate_pivot jc).swap
    have ka := cl _ _ _ kd kd (.inl ma) da
    have core := Forced_k lay fixed
    simp at core
    rcases core with e|e|e|e <;> subst y <;> assumption
  obtain ⟨_,my,xy,g,_⟩:= hist.extra _ _ extra
  exact cl _ _ _ kj (old _ xy) (.inl my) (gate_pivot g)

#print axioms Star.repair
end Safe.US
