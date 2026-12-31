import GpTightScene

namespace Fixed.Tri.Tight
open Build Provide

variable {m w r : Nat} {sel : Nat → Bool}

def Demand (m : Nat) (sel : Nat → Bool) (r : Nat) :=
  ∀ j<2*m, sel j=true → need m j≤r

def Storage (m : Nat) (sel : Nat → Bool) (w : Nat) :=
  ∀ j<2*m, sel j=false → 2*u m j≤w

theorem run_box (h : linear m≤w) (g : optimal m m≤w) (hr : Demand m sel r) :
    (network sel m).Run (ShiftBox w r) m := by
  have t := shift_run h g
  refine ⟨fun a ha => includeCap (t.source a ha),t.beginX,?_,includeCap t.shared,
    fun i hi => includeCap (t.newY i hi),fun i hi => includeCap (t.newX i hi),
    fun i hi => includeCap (t.pair i hi),fun i hi => includeCap (t.lock i hi),
    fun i hi => use_even sel hi g (hr _ (by omega)),
    fun i hi => use_odd sel hi g (hr _ (by omega))⟩
  intro a ha
  have b := t.install a ha
  exact ⟨includeCap b.one,includeCap b.two,includeCap b.three,
    includeCap b.l,includeCap b.r,includeCap b.o⟩

theorem physical {N : Net} (h : N.Run (ShiftBox w r) m) : N.Run RealGate m := by
  refine ⟨fun a ha => (h.source a ha).real,h.beginX,?_,h.shared.real,
    fun i hi => (h.newY i hi).real,fun i hi => (h.newX i hi).real,
    fun i hi => (h.pair i hi).real,fun i hi => (h.lock i hi).real,?_,?_⟩
  · intro t ht
    have b := h.install t ht
    exact ⟨b.one.real,b.two.real,b.three.real,b.l.real,b.r.real,b.o.real⟩
  · intro i hi
    have b := h.even i hi
    exact ⟨b.1.real,b.2.1.real,b.2.2.real⟩
  intro i hi
  have b := h.odd i hi
  exact ⟨b.1.real,b.2.1.real,b.2.2.real⟩

theorem full (m : Nat) (sel : Nat → Bool) : Demand m sel (optimal m m) := by
  intro j hj _
  exact Nat.le_trans (Nat.sub_le _ _) (u_top hj)

theorem run (m : Nat) (sel : Nat → Bool) : (network sel m).Run RealGate m :=
  physical (run_box (w:=linear m+optimal m m) (by omega) (by omega) (full m sel))

theorem has (m : Nat) (sel : Nat → Bool) : (network sel m).Has m := by
  constructor
  · intro t ht
    have q : C m t=((network sel m).pad (target m t)).out :=
      congrArg (C m) (target_back ht).symm
    exact .inr (.inr (.inr (.inl ⟨target m t,Provide.target_bound ht,
      .inr (.inr (.inr (.inr (.inr q))))⟩)))
  constructor
  · intro i hi
    exact .inr (.inr (.inr (.inr (.inl ⟨i,hi,.inr (.inr (.inr rfl))⟩))))
  intro j hj
  have q : T m j=((network sel m).test (turn m j)).last := by
    rw [last,turn_back hj]
  exact .inr (.inr (.inr (.inr (.inr ⟨turn m j,turn_bound hj,.inr (.inr q)⟩))))

#print axioms run_box
#print axioms run
#print axioms has
end Fixed.Tri.Tight
