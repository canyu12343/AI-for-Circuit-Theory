import GpTest

namespace Fixed.Tri.Provide
open Build

variable {m w i t : Nat}

theorem duo_shift (ht : t<4*m+15) (hw : linear m≤w)
    (k : Nat) (hk : k=0 ∨ k=2 ∨ k=4) : ShiftCap w 1 1 (duo m t k) := by
  have z' : z m t (k+1) ∈ cal m t := by
    rcases hk with rfl|rfl|rfl <;> simp [cal]
  have lt := cal_span ht _ z'
  exact cap (root (Nat.sub_pos_of_lt (z_step m t k))) (by omega)

theorem panel_shift (ht : t<4*m+15) (hw : linear m≤w) :
    (panel m t).Run (ShiftCap w) (F (p m t)) := by
  have a := panel_run m t
  have g0 : z m t 0 < linear m := cal_span ht _ (by simp [cal])
  have g2 : z m t 2 < linear m := cal_span ht _ (by simp [cal])
  have g4 : z m t 4 < linear m := cal_span ht _ (by simp [cal])
  have out : ShiftCap w (lo m t) (hi m t) (C m t) := by
    rw [closed]
    exact cap (join a.l.out a.r.out (z2 m t)) (by omega)
  exact ⟨duo_shift ht hw 0 (by decide),duo_shift ht hw 2 (by decide),
    duo_shift ht hw 4 (by decide),
    cap (join a.l.fst a.one.out (z_start m t)) (by omega),
    cap (join a.two.out a.three.out (Nat.sub_pos_of_lt (z24 m t))) (by omega),out⟩

theorem shift_run (h : linear m≤w) (g : optimal m m≤w) :
    (system m).Run (ShiftCap w) m where
  source := by
    intro a ha
    have b := seed_le (dart_bound ha)
    have c := first_le m m
    exact cap (root (seed_pos m (dart m a))) (by omega)
  beginX := rfl
  install := by
    intro t ht
    have p := panel_shift (target_bound ht) h
    unfold Tri.p at p
    rw [owner_eq] at p
    exact p
  shared := cap make_shared (by unfold linear at h;unfold r Q;omega)
  newY := by
    intro i hi
    have b := mono m (Nat.le_of_lt hi)
    exact cap (minus (Nat.sub_pos_of_lt (big m i).1)) (by omega)
  newX := fun i hi => cap (root (opt_pos m (i+1))) (Nat.le_trans (mono m hi) g)
  pair := fun i _ => cap (lock_small (big m i).1) (by have := (big m m).1;omega)
  lock := by
    intro i hi
    have b : e i<B₀ m := link_span hi _ (by simp [link])
    have := B₀_lt m
    have := (big m m).2
    exact cap (lock i) (by omega)
  even := fun _ hi => even hi g
  odd := fun _ hi => odd hi g

theorem real {a b v : Int} (x : ShiftCap w a b v) : RealGate a b v := by
  obtain ⟨_,_,r⟩ := x
  exact r.real

theorem run (m : Nat) : (system m).Run RealGate m := by
  have h := shift_run (m:=m) (w:=linear m+optimal m m) (by omega) (by omega)
  refine ⟨fun a ha => real (h.source a ha),h.beginX,?_,real h.shared,
    fun i hi => real (h.newY i hi),fun i hi => real (h.newX i hi),
    fun i hi => real (h.pair i hi),fun i hi => real (h.lock i hi),?_,?_⟩
  · intro t ht
    have b := h.install t ht
    exact ⟨real b.one,real b.two,real b.three,real b.l,real b.r,real b.o⟩
  · intro i hi
    have b := h.even i hi
    exact ⟨real b.1,real b.2.1,real b.2.2⟩
  intro i hi
  have b := h.odd i hi
  exact ⟨real b.1,real b.2.1,real b.2.2⟩

theorem sharp_shift (h : 12≤m) : (system m).Run (ShiftCap (optimal m m)) m :=
  shift_run (by have := shift_room h;omega) (Nat.le_refl _)

theorem has (m : Nat) : (system m).Has m := by
  constructor
  · intro t ht
    have q : C m t=((system m).pad (target m t)).out :=
      congrArg (C m) (target_back ht).symm
    exact .inr (.inr (.inr (.inl ⟨target m t,target_bound ht,
      .inr (.inr (.inr (.inr (.inr q))))⟩)))
  constructor
  · intro i hi
    exact .inr (.inr (.inr (.inr (.inl ⟨i,hi,.inr (.inr (.inr rfl))⟩))))
  intro j hj
  have q : T m j=((system m).test (turn m j)).last := congrArg (T m) (turn_back hj).symm
  exact .inr (.inr (.inr (.inr (.inr ⟨turn m j,turn_bound hj,.inr (.inr q)⟩))))

#print axioms sharp_shift
#print axioms run
#print axioms has
end Fixed.Tri.Provide
