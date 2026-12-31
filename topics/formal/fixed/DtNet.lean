import DtCharge

namespace Fixed.Two
open Build Ratios

/-- n actual first-layer gates numbered 1,...,n and m terminals numbered
    0,...,m-1. The source 0 of the first layer is the free input. Repeated
    parents, edges from the input, and unused gates are all allowed. -/
structure Plan where
  n : Nat
  m : Nat
  left : Nat → Nat
  right : Nat → Nat
  valid : ∀ j, j<m → left j≤n ∧ right j≤n

def Plan.K (P : Plan) := P.n+P.m

structure Labels where
  first : Nat → Int
  last : Nat → Int

abbrev Rule := Int → Int → Int → Prop

structure Run (P : Plan) (A : Labels) (G : Rule) : Prop where
  root : A.first 0=1
  first : ∀ i, 0<i → i≤P.n → G 1 1 (A.first i)
  last : ∀ j, j<P.m → G (A.first (P.left j)) (A.first (P.right j)) (A.last j)

def Hit (P : Plan) (A : Labels) (t : Int) : Prop :=
  (∃ i, i≤P.n ∧ A.first i=t) ∨ (∃ j, j<P.m ∧ A.last j=t)

def Covers (P : Plan) (A : Labels) (ts : List Int) : Prop := ∀ t∈ts, Hit P A t

def Feasible (P : Plan) (G : Rule) (ts : List Int) : Prop :=
  ∃ A, Run P A G ∧ Covers P A ts

/-- The integer grammar, allowing zero and non-odd values. -/
def Physical (x y z : Int) : Prop := LeftGate x y z ∨ LeftGate y x z

theorem physical_gate {x y z : Int} (g : Physical x y z) : Gate x y z :=
  g.elim LeftGate.gate (fun h => h.gate.swap)

variable {P : Plan} {A : Labels} {ts : List Int} {w : Nat} {G H : Rule}

theorem Run.weaken (g : Run P A G) (h : ∀ {x y z}, G x y z → H x y z) : Run P A H :=
  ⟨g.root,fun i p u => h (g.first i p u),fun j p => h (g.last j p)⟩

theorem Feasible.weaken (g : Feasible P G ts) (h : ∀ {x y z}, G x y z → H x y z) :
    Feasible P H ts := by
  obtain ⟨A,r,c⟩ := g
  exact ⟨A,r.weaken h,c⟩

theorem count_hits (g : Run P A G) (h : Covers P A ts)
    (v : ∀ t∈ts, Ask w t) (d : ts.Nodup) : ts.length ≤ P.K := by
  let source := (List.range P.n).map (fun i => A.first (i+1))
  let sink := (List.range P.m).map A.last
  have b : ts ⊆ source++sink := by
    intro t ht
    apply List.mem_append.mpr
    rcases h t ht with ⟨i,u,eq⟩|⟨j,m,eq⟩
    · have hi : i≠0 := by
        rintro rfl
        rw [g.root] at eq
        have := (v t ht).big
        omega
      exact .inl (List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),
          by rw [show i-1+1=i by omega];exact eq⟩)
    exact .inr (List.mem_map.mpr ⟨j,List.mem_range.mpr m,eq⟩)
  simpa [source,sink,Plan.K] using d.length_le_of_subset b

/-- Normalization may replace a zero by the unit. A target obtained using
    this zero must already be the odd part of the other parent. -/
structure Normal (P : Plan) (A : Labels) (X : Nat → Tip) : Prop where
  root : X 0=Tip.one
  rel : ∀ i, i≤P.n → A.first i=0 ∨ Dyadic (A.first i) (X i).val

theorem Run.normalize (g : Run P A Gate) : ∃ X, Normal P A X := by
  have all : ∀ i, ∃ x : Tip, (i=0 → x=Tip.one) ∧
      (i≤P.n → A.first i=0 ∨ Dyadic (A.first i) x.val) := by
    intro i
    by_cases z : i=0
    · subst i
      exact ⟨Tip.one,fun _ => rfl,fun _ => .inr (by rw [g.root,Tip.unit];simp)⟩
    by_cases b : i≤P.n
    · obtain ⟨x,p⟩ := extract (g.first i (by omega) b)
      exact ⟨x,fun e => (z e).elim,fun _ => p⟩
    exact ⟨Tip.one,fun _ => rfl,fun e => (b e).elim⟩
  refine ⟨fun i => Classical.choose (all i),?_⟩
  exact ⟨(Classical.choose_spec (all 0)).1 rfl,fun i => (Classical.choose_spec (all i)).2⟩

private theorem zero_gate {x y : Int} (g : Gate 0 x y) : Dyadic x y := by
  obtain ⟨p,q,r,h⟩ := g
  exact ⟨q,r,by simpa using h⟩

theorem Normal.direct {X : Nat → Tip} (a : Normal P A X) {i : Nat} (u : i≤P.n)
    {t : Int} (ask : Ask w t) (d : Dyadic (A.first i) t) : (X i).val=t := by
  rcases a.rel i u with z|z
  · exact (dyadic_ne d ask.odd z).elim
  exact odd_same (z.rev.thenEq d) (X i).odd ask.odd

theorem Normal.restore {X : Nat → Tip} (a : Normal P A X) (g : Run P A Gate)
    {t : Int} (ask : Ask w t) (h : Hit P A t) :
    (∃ i, i≤P.n ∧ (X i).val=t) ∨
    (∃ j, j<P.m ∧ A.last j=t ∧ Gate (X (P.left j)).val (X (P.right j)).val t) := by
  rcases h with ⟨i,u,e⟩|⟨j,u,e⟩
  · exact .inl ⟨i,u,a.direct u ask (by rw [e];simp)⟩
  have r := g.last j u
  rw [e] at r
  obtain ⟨l,k⟩ := P.valid j u
  rcases a.rel _ l with z|z
  · rw [z] at r
    exact .inl ⟨_,k,a.direct k ask (zero_gate r)⟩
  rcases a.rel _ k with y|y
  · rw [y] at r
    exact .inl ⟨_,l,a.direct l ask (zero_gate r.swap)⟩
  exact .inr ⟨j,u,e,r.transfer z y (.same _)⟩

#print axioms Normal.restore
#print axioms Run.normalize
end Fixed.Two
