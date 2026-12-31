import QfBypass

/- Budget for obtaining selected components, charged only when needed. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

variable {H J T U V X Y A B P : Poly} {c e f g : Mon} {F R L : Cells} {bgt : Nat}


theorem Edge.pick (e : Edge X Y H a b) (run : RationalRun l)
    (x0 : Know l (comp q d X (i-a.s))) (y0 : Know l (comp q d Y (i-b.s))) :
    ∃ m,Add l m 1 ∧ Know m (comp q d H i) := by
  rw [e.component]
  exact Know.buy run (x0.scale e.ca) (y0.scale e.cb)

theorem Edge.both (e : Edge X Y H a b)
    (x0 : Shows l q d X) (y0 : Shows l q d Y) (new : ¬Know l (comp q d H i)) :
    Active q X (i-a.s) ∧ Active q Y (i-b.s) := by
  rw [e.component] at new
  constructor
  · apply Classical.byContradiction;intro u
    rw [comp_zero u,Rat.mul_zero,Rat.zero_add] at new
    exact new ((y0 _).scale e.cb)
  apply Classical.byContradiction;intro u
  rw [comp_zero u,Rat.mul_zero,Rat.add_zero] at new
  exact new ((x0 _).scale e.ca)

theorem Edge.opening (e : Edge J Y T f g) (n : q≠0) (iy : Y∈J::G)
    (sT : Simple q T) (live : Active q T i)
    (cov : Covers l q d G) (js : Know l (comp q d J (i-f.s))) : Shows l q d J := by
  rcases List.mem_cons.mp iy with rfl|iy
  · exact e.repeated sT live js n
  exact e.different sT live js n (cov _ iy)

structure Stock (l : List Rat) (q d : Int) (G : Cells) (H : Poly) : Prop where
  nz : q≠0
  run : RationalRun l
  all : Covers l q d G
  cap : ∀ x∈H::G,width q x≤width q H
  many : 2≤width q H
  sep : width q H=2 → PairSep q H
  buy : ∀ m,l⊆m→RationalRun m→∀ i,∃ p,Add m p 1 ∧ Know p (comp q d H i)
  square : 3≤width q H → ∃ X∈G,∃ a b,Edge X X H a b

theorem InvoiceFull.stock (h : InvoiceFull l q d G X Y H a b) (f : Formal G)
    (v : mixed q G=2) (F0 : Invoice l q d G) (n : q≠0)
    (ix : X ∈ G) (iy : Y ∈ G) (e : Edge X Y H a b)
    (sp : width q H=2 → PairSep q H) : Stock l q d G H := by
  refine ⟨n,F0.run,F0.all,?_,h.many,sp,?_,?_⟩
  · intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.le_refl _
    have:=(F0.second v).2 x m
    have:=h.budget
    omega
  · exact (e.defer F0.all ix iy h.clear.mixed).buy
  intro w
  have eq:=wide_unique f (by exact Nat.le_of_eq v) ix iy
    (by rw [h.wx];exact w) (by rw [h.wy];exact w)
  subst Y
  exact ⟨_,ix,_,_,e⟩

namespace Stock

theorem take (s0 : Stock l q d G H) (ix : X∈H::G)
    (sub : l⊆m) (r : RationalRun m) (i : Int) :
    ∃ p,Add m p 1 ∧ Know p (comp q d X i) := by
  rcases List.mem_cons.mp ix with rfl|ix
  · exact s0.buy _ sub r i
  exact ⟨_,.skip r _,(s0.all _ ix i).mono sub⟩

/-- Unless both parents are H we can obtain a component of J for two. -/
theorem quick (s0 : Stock l q d G H)
    (ix : X∈H::G) (iy : Y∈H::G) (e : Edge X Y J c b)
    (diff : ¬(X=H ∧ Y=H)) (i : Int) :
    ∃ m,Add l m 2 ∧ Know m (comp q d J i) := by
  by_cases h:X=H
  · have hy := (List.mem_cons.mp iy).resolve_left (fun eq=>diff ⟨h,eq⟩)
    obtain ⟨m,w,v⟩:=s0.take ix (List.Subset.refl _) s0.run (i-c.s)
    obtain ⟨_,t,k⟩:=e.pick w.run v ((s0.all _ hy _).mono w.sub)
    exact ⟨_,w.chain t,k⟩
  have hx := (List.mem_cons.mp ix).resolve_left h
  obtain ⟨m,w,v⟩:=s0.take iy (List.Subset.refl _) s0.run (i-b.s)
  obtain ⟨_,t,k⟩:=e.pick w.run ((s0.all _ hx _).mono w.sub) v
  exact ⟨_,w.chain t,k⟩

theorem single (s0 : Stock l q d G H) (b0 : Born (H::G) J)
    (cov : Covers p q d (H::G)) (new : ¬Know p (comp q d J i))
    (apart : Excludes q d H J) :
    ∃ m,Add l m (width q H) ∧ Know m (comp q d J i) := by
  obtain ⟨X,ix,Y,iy,c,e,birth⟩:=b0
  by_cases both:X=H ∧ Y=H
  · obtain ⟨rfl,rfl⟩:=both
    obtain ⟨m,w,v⟩:=s0.buy _ (List.Subset.refl _) s0.run (i-c.s)
    by_cases wh:width q Y=2
    · obtain ⟨x,y⟩:=birth.both (cov _ ix) (cov _ iy) new
      have same : (i-c.s)%q=(i-e.s)%q := by
        apply Classical.byContradiction;intro off
        obtain ⟨j,t,_,h,e⟩:=pair_single d birth wh (s0.sep wh) x y off
        exact apart _ h j e.symm
      obtain ⟨_,t,k⟩:=birth.pick w.run v (v.shift s0.nz same)
      exact ⟨_,(w.chain t).weaken s0.many,k⟩
    obtain ⟨_,u,j⟩:=s0.buy _ w.sub w.run (i-e.s)
    obtain ⟨_,t,k⟩:=birth.pick u.run (v.mono u.sub) j
    exact ⟨_,((w.chain u).chain t).weaken (by have:=s0.many;omega),k⟩
  obtain ⟨_,w,k⟩:=s0.quick ix iy birth both i
  exact ⟨_,w.weaken s0.many,k⟩

end Stock
#print axioms Stock.single
end
end Breakpoint.Project
