import GaUsage
import GpGeoLink
namespace Fixed.Tri
open Low Ratios
variable {m i j a b : Nat} {K L : List Nat}

/-- Recognition without an implicit choice of output positions. -/
theorem spaced_eq (p : Spaced K) (q : Spaced L) (h : binary K=binary L) : K=L := by
  have len := (thin (Dyadic.same (binary K))).enough q.far (by rw [h];exact .same _)
  have le := (thin (Dyadic.same (binary L))).enough p.far (by rw [h];exact .same _)
  have f := Single.rigid_two q.far ((colored_sum _).trans h) (by simp [colored,le])
  have w : K.Perm L := by simpa [colored,Function.comp_def] using f.map Prod.snd
  exact List.Perm.eq_of_pairwise (le:=fun i j => i+Q≤j)
    (by intros;omega) p q w

theorem P_inj (e : P i=P j) : i=j := by
  have f := spaced_eq (link_sp i) (link_sp j) e
  simp [link,Tri.e,Q] at f;omega

theorem T_inj (hi : i<2*m) (hj : j<2*m) (e : T m i=T m j) : i=j := by
  have f := spaced_eq (ask_sp hi) (ask_sp hj) e
  simp [ask,s,Q] at f;omega

theorem impossible_both {n : Nat} {F G : Fin n → Int}
    (inj : Function.Injective F) (q : Fin n) (a b : Fin n) (ne : a≠b)
    (others : ∀ i, i≠q → ∃ j,F i=G j)
    (lost : ∀ i, i≠q → F i≠G a ∧ F i≠G b) : False := by
  have choose : ∀ i, ∃ j, (i=q ∧ j=a) ∨ (i≠q ∧ F i=G j) := by
    intro i
    by_cases h : i=q
    · exact ⟨a,.inl ⟨h,rfl⟩⟩
    obtain ⟨t,p⟩ := others i h
    exact ⟨t,.inr ⟨h,p⟩⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice choose
  have ix : Function.Injective f := by
    intro i j u
    rcases hf i with ⟨rfl,v⟩|⟨e,v⟩ <;> rcases hf j with ⟨r,s⟩|⟨r,s⟩
    · exact r.symm
    · rw [←u,v] at s
      exact ((lost j r).1 s).elim
    · rw [u,s] at v
      exact ((lost i e).1 v).elim
    apply inj;rw [v,s,u]
  obtain ⟨i,v⟩ := fill ix b
  rcases hf i with ⟨_,g⟩|⟨e,g⟩
  · exact ne (g.symm.trans v)
  rw [v] at g
  exact (lost i e).2 g

end Fixed.Tri
