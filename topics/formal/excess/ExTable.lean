import ExArc

/-!
A table of directed incidence vectors for ordinary labels. The undirected
graph used for reachability retains each vertex in every foreign copy,
rather than collapsing an outside input link to a pure global input.
-/

namespace Excess

structure Edge (n : Nat) where
  src : Node n
  dst : Node n

abbrev Table (n : Nat) := Nat → Edge n

variable {n : Nat} {b : Board n} {E : Table n} {c : Nat}
  {s : List (Fin n)} {u v : Node n} {e : Edge n}

def word (E : Table n) (x : Nat) := arc (E x).src (E x).dst

def View (e : Edge n) (u v : Node n) : Prop :=
  (e.src = u ∧ e.dst = v) ∨ (e.src = v ∧ e.dst = u)

theorem View.flip (p : View e u v) : View e v u := p.symm

/-- The structural table conditions refer only to one ordinary label or
    two equal edges. The ground loop represents a zero projected word. -/
structure Positions (b : Board n) (E : Table n) : Prop where
  signal : ∀ {z c}, b.copy z = some c →
    ∃ k, (E z).src = .point c k ∧ EndHere c (E z).dst ∧
      Node.point c k ≠ (E z).dst
  localEnds : ∀ {x c}, Ordinary b x → b.touch x = some c →
    Near c (E x).src ∧ Near c (E x).dst
  outside : ∀ {x c}, Ordinary b x → b.touch x ≠ some c →
    ∀ k, Node.point c k ≠ (E x).src ∧ Node.point c k ≠ (E x).dst
  tagged : ∀ {x i}, Ordinary b x →
    (E x).src = .index i ∨ (E x).dst = .index i → b.index x = some i
  notInput : ∀ {x}, Ordinary b x → ∀ i, ¬ View (E x) (.index i) .ground
  unique : ∀ {z c x}, b.copy z = some c → Ordinary b x →
    View (E x) (E z).src (E z).dst → x = z

/-- An allocated copy provides local edges for its labels. A virtual
    input edge is live precisely when its index has been paid for. -/
inductive Side (b : Board n) (E : Table n) (s : List (Fin n)) (c : Nat) :
    Node n → Node n → Prop → Prop
  | ordinary {x u v} : Ordinary b x → b.touch x = some c → View (E x) u v →
      Side b E s c u v (Ready b s c x)
  | paid {i u v} : View ⟨.index i, .ground⟩ u v → Side b E s c u v (i ∈ s)

def live (b : Board n) (E : Table n) (s : List (Fin n)) (c : Nat) : Graph n :=
  fun u v => ∃ p : Prop, Side b E s c u v p ∧ p

theorem live_sym : Symmetric (live b E s c) := by
  intro u v h
  obtain ⟨p, side, hp⟩ := h
  refine ⟨p, ?_, hp⟩
  cases side with
  | ordinary o t a => exact .ordinary o t a.flip
  | paid a => exact .paid a.flip

theorem live_selected (i : Fin n) (hi : i ∈ s) :
    live b E s c (.index i) .ground :=
  ⟨i ∈ s, .paid (Or.inl ⟨rfl, rfl⟩), hi⟩

/-- The three mark patterns in the paper, closed under permutations.
    The first covers equal-mark signals with one public edge, the second
    the directed fork, and the third an AND port pair and its output. -/
inductive Face : Prop → Prop → Prop → Prop
  | publicEdge (x : Prop) : Face True x x
  | wire (x y : Prop) : (x → y) → Face x x y
  | conjunction (x y : Prop) : Face x y (x ∧ y)
  | rotate {p q r} : Face p q r → Face q r p
  | swap {p q r} : Face p q r → Face q p r

theorem Face.closed {p q r : Prop} (h : Face p q r) :
    (p → q → r) ∧ (q → r → p) ∧ (r → p → q) := by
  induction h with
  | publicEdge x => exact ⟨fun _ a => a, fun _ _ => True.intro, fun a _ => a⟩
  | wire x y imp => exact ⟨fun a _ => imp a, fun a _ => a, fun _ a => a⟩
  | conjunction x y => exact ⟨And.intro, fun _ a => a.1, fun a _ => a.2⟩
  | rotate _ ih => exact ⟨ih.2.1, ih.2.2, ih.1⟩
  | swap _ ih => exact ⟨fun a b => ih.1 b a, fun a b => ih.2.2 b a,
      fun a b => ih.2.1 b a⟩

/-- This remaining combinatorial check is a classification of triangles
    in a static table. It mentions neither programs nor arithmetic gates. -/
def Triangles (b : Board n) (E : Table n) : Prop :=
  ∀ (s : List (Fin n)) (c : Nat), ¬ b.accepts s →
    ∀ {u v w : Node n}, u ≠ v → u ≠ w → v ≠ w →
    ∀ {p q r : Prop}, Side b E s c u w p → Side b E s c w v q →
      Side b E s c u v r → Face p q r

theorem Positions.direct (pos : Positions b E) {z : Nat} (hz : b.copy z = some c)
    (h : live b E s c (E z).src (E z).dst) : b.marked s z := by
  obtain ⟨p, side, hp⟩ := h
  cases side with
  | @ordinary x _ _ o t a =>
    have eq := pos.unique hz o a
    subst x
    exact hp hz
  | paid a =>
    obtain ⟨k, src, _, _⟩ := pos.signal hz
    simp [View, src] at a

theorem via_mark (lay : Layout b) (pos : Positions b E) (tri : Triangles b E)
    (no : ¬ b.accepts s) {z : Nat} (hz : b.copy z = some c)
    (h : Via (live b E s c) (E z).src (E z).dst) : b.marked s z := by
  rcases h with edge | ⟨w, left, right⟩
  · exact pos.direct hz edge
  by_cases uw : (E z).src = w
  · subst w; exact pos.direct hz right
  by_cases vw : (E z).dst = w
  · subst w; exact pos.direct hz left
  obtain ⟨p, hp, ptrue⟩ := left
  obtain ⟨q, hq, qtrue⟩ := right
  obtain ⟨k, src, _, ne⟩ := pos.signal hz
  have uv : (E z).src ≠ (E z).dst := by rwa [src]
  have side : Side b E s c (E z).src (E z).dst (Ready b s c z) :=
    .ordinary (List.mem_cons_of_mem _ (lay.requested hz)) (lay.location hz)
      (Or.inl ⟨rfl, rfl⟩)
  exact (tri s c no uv uw vw hp hq side).closed.1 ptrue qtrue hz

end Excess
