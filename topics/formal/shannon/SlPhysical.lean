import SlList
import SlShadow

namespace Shift.Count

/-- Every coefficient in a history is an integer. Zero, repetitions and
    unused entries are allowed. The two parents need not be different. -/
inductive Hist : List Int → Prop where
  | base : Hist []
  | add {xs : List Int} {x y z : Int} (prev : Hist xs)
      (hx : x ∈ 1 :: xs) (hy : y ∈ 1 :: xs)
      (s t : Bool) (p q r : Nat)
      (exactShift : (2:Int)^r * z = scale s p x + scale t q y) :
      Hist (z :: xs)

/-- The output also gets a free sign and arbitrary exact wire shift. -/
def Makes (g : Nat) (z : Int) : Prop :=
  ∃ xs, Hist xs ∧ xs.length ≤ g ∧
    ∃ x ∈ (1 : Int) :: xs, ∃ s p r, scale false r z = scale s p x

/-- Every reachable list, including its dead entries, has a normalized
    history with one relative label in an alphabet of size 2n. -/
theorem normalize {n : Nat} (hp : 0 < n) {xs : List Int} (h : Hist xs) :
    ∃ ys, Reach 1 (opR n) (2*n) ys ∧ ys.length = xs.length ∧
      ∀ x ∈ (1:Int) :: xs, ∃ a ∈ (1:Int) :: ys, Shadow n x a := by
  induction h with
  | base =>
    refine ⟨[],.empty,rfl,?_⟩
    intro x hx
    have e : x = 1 := by simpa using hx
    exact ⟨1,by simp, e ▸ shadow_self x⟩
  | @add xs x y z _ hx hy s t p q r eq ih =>
    obtain ⟨ys,hy',le,sim⟩ := ih
    obtain ⟨a,ha,ea⟩ := sim x hx
    obtain ⟨b,hb,eb⟩ := sim y hy
    obtain ⟨i,hi,es⟩ := (ea.push s p).plus (eb.push t q) hp
    have ez : Shadow n z (opR n i a b) := by
      apply shadow_pull hp false r
      have hl : scale false r z = scale s p x + scale t q y := by
        simpa [scale,sign] using eq
      rw [hl]
      exact es
    refine ⟨opR n i a b :: ys, .step hy' ha hb hi, by simp [le], ?_⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with h1|h2|h3
    · exact ⟨1,by simp,by rw [h1]; exact shadow_self 1⟩
    · exact ⟨opR n i a b,by simp,by rw [h2]; exact ez⟩
    · obtain ⟨u,hu,eu⟩ := sim c (List.mem_cons_of_mem _ h3)
      exact ⟨u,by simp only [List.mem_cons] at hu ⊢; grind,eu⟩

theorem simulate {n g : Nat} (hp : 0 < n) {z : Int} (h : Makes g z) :
    ∃ a ∈ catalog 1 (opR n) (2*n) g, Shadow n z a := by
  obtain ⟨xs,hx,hg,x,hxx,s,p,r,eq⟩ := h
  obtain ⟨ys,hy,le,sim⟩ := normalize hp hx
  obtain ⟨a,ha,ea⟩ := sim x hxx
  refine ⟨a,in_catalog 1 (opR n) (2*n) g hy ha (by omega),?_⟩
  apply shadow_pull hp false r
  rw [eq]
  exact ea.push s p

end Shift.Count
