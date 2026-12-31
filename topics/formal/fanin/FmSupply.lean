import FmGrid

namespace FanIn.Mixed
open FanIn.Tail

/-- An actual label together with the powers that can be used as taps.
The exponent-zero condition is a deadline for the label itself. -/
def Powers (g : Nat) (net : Graph) (time V x : Nat) : Prop :=
  ∀ v≤V, Ready net time (g^v*x)

variable {d W S i g V time k x t n : Nat} {b : Block} {c : Group}
  {net out : Graph}

theorem Powers.basic (h : Powers g net time V x) : Ready net time x :=
  by simpa using h 0 (Nat.zero_le _)

theorem Powers.keep (e : Extends g net out n) (h : Powers g net time V x) :
    Powers g out time V x := fun _ hv => e.saved (h _ hv)

theorem Powers.later (h : Powers g net time V x) (le : time≤t) :
    Powers g net t V x := fun _ hv => (h _ hv).later le

/-- No multiplication gates are needed to obtain the inputs for a long
group: all powers occur physically in the original graph. -/
theorem Grid.store (h : Grid d W i c.slots) (dw : W≤d)
    (lim : c.more.length*d+W≤V) (start : Ready net time c.first.value)
    (old : ∀ z∈c.more, Powers g net time V z.value) :
    c.Stored g net time := by
  intro y hy
  rcases List.mem_cons.mp hy with eq|tail
  · exact eq.symm ▸ start
  · obtain ⟨z,hz,eq⟩ := List.mem_map.mp tail
    exact eq ▸ old _ hz _ (Nat.le_trans (Nat.le_of_lt (h.relative dw hz).2) lim)

/-- All conditions concern the original window layout and stored values.
Short slots need no powers other than the tap value itself. -/
structure Supplied (g : Nat) (net : Graph) (time d W k V : Nat) (b : Block) : Prop where
  grid : Packed d W b.S 0 b.gs
  arity : ∀ c∈b.gs, c.more.length=(g-1)*c.steps
  cap : ∀ c∈b.gs, c.steps≤k
  lim : ∀ c∈b.gs, c.more.length*d+W≤V
  first : ∀ c∈b.gs, Ready net time c.first.value
  taps : ∀ c∈b.gs, ∀ z∈c.more, Powers g net time V z.value
  shifts : ∀ y∈b.terms, Ready net time y

theorem Supplied.prepared (s : Supplied g net time d W k V b) (dw : W≤d) :
    b.Prepared g net time k :=
  ⟨s.grid.order dw (Nat.zero_le _),s.grid.valid dw s.arity,s.cap,
    s.grid.perGroup fun _ h _ w => w.store dw (s.lim _ h) (s.first _ h) (s.taps _ h),
    s.shifts⟩

theorem Supplied.count (s : Supplied g net time d W k V b) (dw : W≤d) :
    b.S=slots b.gs*d ∧ slots b.gs=b.gs.length+(g-1)*sideCount b.gs :=
  ⟨by simpa using s.grid.height,slot_account (s.prepared dw).valid⟩

end FanIn.Mixed
