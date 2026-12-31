import SkTrace
import SqGridSpec

namespace Single.Square

abbrev Item := Nat × List Nat

/-- Equally large distinct subtrees use disjoint leaves. -/
def Away (p q : Item) := p.2.length = q.2.length → Apart p.2 q.2

theorem reverse {p q : Item} (h : Away p q) : Away q p :=
  fun l x hx h' => h l.symm x h' hx

theorem disjoint_same {q : Tree} (g : q.leaves.Nodup) : q.trace.Pairwise Away := by
  induction q with
  | leaf => exact List.Pairwise.nil
  | join i l r hl hr =>
    obtain ⟨nl,nr,a⟩ := List.nodup_append.mp g
    rw [Tree.trace,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,hl nl,hr nr,?_⟩
    · rintro ⟨j,xs⟩ h e
      have p := l.pos
      have t := r.pos
      change (l.leaves++r.leaves).length = xs.length at e
      rw [List.length_append] at e
      rcases List.mem_append.mp h with m | m <;> have := (Tree.cut m).2.2 <;> omega
    · rintro ⟨j,xs⟩ h ⟨k,ys⟩ w _
      intro x u v
      exact a x ((Tree.cut h).1 u) x ((Tree.cut w).1 v) rfl

theorem gate_count (q : Tree) : q.trace.length + 1 = q.leaves.length := by
  induction q with
  | leaf => rfl
  | join i l r hl hr =>
    simp only [Tree.trace,Tree.leaves,List.length_cons,List.length_append]
    omega

namespace Web
variable {W : Web} {t xs ys : List Nat} {F : Nat → List Nat} {v w : Nat}

/-- Two rows sharing two different positions must coincide. -/
theorem Realized.only (R : W.Realized t F) (hv : v<W.m) (hw : w<W.m)
    (sub1 : xs ⊆ F v) (sub2 : xs ⊆ F w) (nd : xs.Nodup) (len : 2 ≤ xs.length) :
    v = w := by
  cases xs with
  | nil => simp at len
  | cons a s =>
    cases s with
    | nil => simp at len
    | cons b u =>
      by_cases same : v=w
      · exact same
      have bmem : b ∈ a::b::u := List.mem_cons_of_mem _ List.mem_cons_self
      have eq := R.linear v hv w hw same a (sub1 List.mem_cons_self)
        (sub2 List.mem_cons_self) b (sub1 bmem) (sub2 bmem)
      exact ((List.nodup_cons.mp nd).1 (eq.symm ▸ List.mem_cons_self)).elim

theorem Realized.four (R : W.Realized t F) (hv : v<W.m) :
    (F v).length = 4 ∧ (F v).Nodup ∧ F v ⊆ t := by
  obtain ⟨_,_,_,_,e,_,a,b⟩ := R.block v hv
  exact ⟨by rw [e];rfl,a,b⟩

theorem pin {x a b : Nat} (eq : xs.map (·+a) = ys.map (·+b)) (mx : x∈xs) :
    ∃ y ∈ ys, x+a = y+b := by
  have h : x+a∈ys.map (·+b) := eq ▸ List.mem_map.mpr ⟨x,mx,rfl⟩
  obtain ⟨y,hy,e⟩ := List.mem_map.mp h
  exact ⟨y,hy,e.symm⟩

theorem Realized.tile (R : W.Realized t F) (sx : xs ⊆ t) (sy : ys ⊆ t)
    (nd : xs.Nodup) (lo : 2≤xs.length) (d : Apart xs ys) (h : Related xs ys) :
    ∃ v, v < W.m ∧ xs ⊆ F v ∧ ys ⊆ F v := by
  obtain ⟨a,b,h⟩ := h
  have two : ∃ x ∈ xs, ∃ z ∈ xs, x≠z := by
    cases xs with
    | nil => simp at lo
    | cons x u =>
      cases u with
      | nil => simp at lo
      | cons z s =>
        refine ⟨x,List.mem_cons_self,z,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
        intro e
        exact (List.nodup_cons.mp nd).1 (e.symm ▸ List.mem_cons_self)
  obtain ⟨x,hx,z,hz,ne⟩ := two
  obtain ⟨y,hy,e⟩ := pin h hx
  have xy : x ≠ y := by intro eq; exact d x hx (eq.symm ▸ hy)
  have square : ∀ u∈xs, ∀ r∈ys, u≠x → u+a=r+b →
      ∃ v, v < W.m ∧ x∈F v ∧ y∈F v ∧ u∈F v ∧ r∈F v := by
    intro u mu r mr nx er
    rcases R.equal x (sx hx) r (sy mr) u (sx mu) y (sy hy) (by omega) with l|l|⟨v,hv,_,s⟩
    · omega
    · omega
    · exact ⟨v,hv,s (by simp),s (by simp),s (by simp),s (by simp)⟩
  obtain ⟨w,hw,f⟩ := pin h hz
  obtain ⟨v,hv,xv,yv,_,_⟩ := square z hz w hw (Ne.symm ne) f
  have same : ∀ u∈xs, ∀ r∈ys, u+a=r+b → u∈F v ∧ r∈F v := by
    intro u mu r mr e'
    by_cases nx : u=x
    · have : r=y := by omega
      exact ⟨nx.symm ▸ xv,this.symm ▸ yv⟩
    obtain ⟨j,hj,xj,yj,uj,rj⟩ := square u mu r mr nx e'
    by_cases s : j=v
    · subst j;exact ⟨uj,rj⟩
    exact (xy (R.linear j hj v hv s x xj xv y yj yv)).elim
  refine ⟨v,hv,?_,?_⟩
  · intro u mu
    obtain ⟨r,mr,er⟩ := pin h mu
    exact (same u mu r mr er).1
  · intro r mr
    obtain ⟨u,mu,er⟩ := pin h.symm mr
    exact (same u mu r mr er.symm).2

#print axioms Realized.tile
end Web
end Single.Square
