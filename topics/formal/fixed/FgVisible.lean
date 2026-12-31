import FgMod
namespace Fixed.Low
open Ratios
open Probes (Block)
variable {i j k c : Axis} {x y z d u v w : Int} {t : Nat}

def seen (i : Axis) (x : Int) : Prop := ¬modulus i ∣ x

theorem invert (i : Axis) (a : Shift) (x : Int) :
    modulus i ∣ a.weight*x ↔ modulus i ∣ x := by
  constructor
  · intro h
    unfold Shift.weight at h
    split at h
    · exact Chunk.strips i _ _ h
    rw [Int.neg_mul,Int.dvd_neg] at h
    exact Chunk.strips i _ _ h
  exact Int.dvd_mul_of_dvd_right

theorem tagOff (g : Dyadic d mark) (i : Axis) : modulus i ∣ d := by
  obtain ⟨p,q,e⟩ := g
  rw [←invert i p d,e,invert]
  exact (mask i none).mpr (by simp)

theorem onL (g : Gate x y z) (hx : seen c x) (hy : modulus c ∣ y) : seen c z := by
  obtain ⟨p,q,r,e⟩ := g
  intro f
  have h := Int.dvd_sub ((invert c r _).mpr f) ((invert c q _).mpr hy)
  rw [←e,Int.add_sub_cancel,invert] at h
  exact hx h

theorem Direction.visible (h : Direction i j x u) (ne : i≠j) : seen i x ∧ seen j x := by
  obtain ⟨p,q,r,_,e⟩ := h
  have g : Gate (unit i) (unit j) x := ⟨p,q,r,e⟩
  have a : ∀ l, seen l (unit l) := fun l v => ((mask l (some l)).mp v) rfl
  have b : ∀ l s : Axis, l≠s → modulus l ∣ unit s :=
    fun l s v => (mask l (some s)).mpr (by simp [v.symm])
  exact ⟨onL g (a _) (b _ _ ne),onL g.swap (a _) (b _ _ ne.symm)⟩

theorem Direction.off (h : Direction i j x u) (a : i≠c) (b : j≠c) :
    modulus c ∣ x := by
  obtain ⟨p,q,r,_,e⟩ := h
  rw [←invert c r x,←e]
  exact Int.dvd_add ((invert c p _).mpr ((mask c (some i)).mpr (by simp [a])))
    ((invert c q _).mpr ((mask c (some j)).mpr (by simp [b])))

theorem askOff (h : c≠0) (t : Nat) : modulus c ∣ ask t :=
  Int.dvd_add (tagOff (Dyadic.same _) _)
    (Int.dvd_mul_of_dvd_right ((mask c (some 0)).mpr (by simp [h.symm])))

theorem exclude (ne : i≠j) (a : seen i x) (b : seen j x) (t : Nat) : x≠ask t := by
  rintro rfl
  by_cases u : i=0
  · exact b (askOff (by rw [←u];exact ne.symm) t)
  exact a (askOff u t)

theorem Direction.excludes (h : Direction i j x u) (ne : i≠j) :
    ∀ t, x≠ask t := exclude ne (h.visible ne).1 (h.visible ne).2

theorem Direction.withTag (h : Direction i j x u) (ne : i≠j)
    (tag : Dyadic d mark) (g : Gate x d z) :
    ∀ t, z ≠ ask t := by
  obtain ⟨a,b⟩ := h.visible ne
  exact exclude ne (onL g a (tagOff tag _)) (onL g b (tagOff tag _))

theorem Direction.joined (a : Direction i j x u) (b : Direction i k y v)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) (g : Gate x y z) :
    ∀ t, z ≠ ask t :=
  exclude jk (onL g (a.visible ij).2 (b.off ij jk.symm))
    (onL g.swap (b.visible ik).2 (a.off ik jk))

end Fixed.Low
