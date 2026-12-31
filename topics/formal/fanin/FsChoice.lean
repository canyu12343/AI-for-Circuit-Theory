import FsStack

/-! The plan may be chosen a layer at a time. Extending the preliminary
list changes neither an earlier representative nor any numerical data
of a completed layer. Planning uses the fixed incoming prefix, before
the bridge itself is executed. -/
namespace FanIn.Star
open FanIn.Mixed

def item (g y : Nat) : Entry := ⟨y,width g (y+1),0⟩
def palette (g : Nat) (rs : List Request) := (entries g 1 rs).map (item g)

variable {g initial V x : Nat} {xs : List Nat} {rs more : List Request}
  {book larger : List Entry} {ls : List Layer} {l : Layer}

theorem palette_append (g : Nat) (rs more : List Request) :
    palette g (rs++more)=palette g rs++
      (entries g (lastValue g 1 rs) more).map (item g) := by
  rw [palette,palette,entries_append,List.map_append]

theorem palette_ok (hg : 2≤g) (good : Valid rs) : ∀ e∈palette g rs, e.ok g := by
  intro e he
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp he
  subst e
  have pos := (List.pairwise_cons.mp (entries_spec hg (x:=1) (by decide) good).2.1).1 _ hy
  exact ⟨by show 0<y; omega,(width_spec hg (y+1)).2.1⟩

theorem palette_present (h : List.Sublist (entries g 1 rs).reverse xs) :
    Contains (palette g rs) xs := by
  intro y hy
  rcases hy with ⟨_,rfl⟩|⟨e,he,eq,_⟩
  · exact List.mem_cons_self ..
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    change z=y at eq
    subst z
    exact List.mem_cons_of_mem _ (h.subset (List.mem_reverse.mpr hz))

theorem source_mono (more : book ⊆ larger) (h : Source g book ls V x) :
    Source g larger ls V x := by
  rcases h with stock|h
  · rcases stock with unit|⟨e,m,eq,v⟩
    · exact .inl (.inl unit)
    · exact .inl (.inr ⟨e,more m,eq,v⟩)
  · exact .inr h

theorem next_mono (more : book ⊆ larger) (h : Next g book initial ls l) :
    Next g larger initial ls l := by
  refine ⟨h.feed,h.eps,h.high,h.budget,h.residues,?_⟩
  intro b hb
  obtain ⟨d,W,V,a⟩ := h.place b hb
  exact ⟨d,W,V,a.grid,a.dw,a.arity,a.cap,a.lim,
    fun _ hc => source_mono more (a.first _ hc),
    fun _ hc _ hz => source_mono more (a.taps _ hc _ hz),
    fun _ hz => source_mono more (a.shifts _ hz)⟩

theorem scheduled_mono (more : book ⊆ larger) (h : Scheduled g book initial ls) :
    Scheduled g larger initial ls := by
  induction ls with
  | nil => trivial
  | cons l ls ih => exact ⟨ih h.1,next_mono more h.2⟩

theorem extend_plan (h : Scheduled g (palette g rs) initial ls) (extra : List Request) :
    Scheduled g (palette g (rs++extra)) initial ls := by
  apply scheduled_mono _ h
  intro e he
  rw [palette_append]
  exact List.mem_append.mpr (.inl he)

/-- The seed requests come first. At each further layer choose another
finite list and then a numerical pattern referencing only the resulting
palette and the pre-existing layers. Choices need not be independent. -/
inductive Planned (g initial : Nat) : List Request → List Layer → Prop where
  | seed (rs : List Request) : Planned g initial rs []
  | step {rs : List Request} {ls : List Layer} (past : Planned g initial rs ls) (more : List Request) (l : Layer)
      (next : Next g (palette g (rs++more)) initial ls l)
      (short : ∀ b∈l.blocks, Short b.gs) :
      Planned g initial (rs++more) (l::ls)

theorem Planned.ready (p : Planned g initial rs ls) :
    Scheduled g (palette g rs) initial ls ∧ Plain ls := by
  induction p with
  | seed => exact ⟨by trivial,by simp [Plain]⟩
  | step _ more l next short ih =>
    refine ⟨⟨extend_plan ih.1 more,next⟩,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with eq|old
    · subst a
      exact short
    · exact ih.2 _ old

end FanIn.Star
