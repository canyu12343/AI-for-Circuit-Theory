import SkBoard

namespace Single

/-- Equality of two ordered differences is either the zero difference
    or equality of the two ordered pairs. The zero case includes injectivity. -/
def UniqueDifferences (n:Nat) (mark:Nat→Nat) : Prop :=
  ∀{i j k l:Nat},i<n → j<n → k<n → l<n →
    mark i + mark l = mark k + mark j →
    (i=j ∧ k=l) ∨ (i=k ∧ j=l)

/-- Two different rows have at most one common nonzero column.  The
    adjacency relation need not have constant degree and may have empty rows. -/
def SimpleRows (rows cols:Nat) (edge:Nat→Nat→Prop) : Prop :=
  ∀{r s u v:Nat},r<rows → s<rows → r≠s → u<cols → v<cols → u≠0 → v≠0 →
    edge r u → edge s u → edge r v → edge s v → u=v

structure Grid where
  rows : Nat
  cols : Nat
  rowMark : Nat → Nat
  colMark : Nat → Nat
  scale : Nat
  edge : Nat → Nat → Prop
  rowDiff : UniqueDifferences rows rowMark
  colDiff : UniqueDifferences cols colMark
  wide : ∀c,c<cols → 2*colMark c < scale
  simple : SimpleRows rows cols edge

namespace Grid
variable {r s i j k l u v x y z t a b:Nat}

/-- Elementary decoding by a sufficiently large radix. -/
theorem split (eq:a*i+x=a*j+y) (lx:x<a) (ly:y<a) : i=j ∧ x=y:=by
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · have:=Nat.mul_le_mul_left a (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at this;omega
  · subst i;omega
  have:=Nat.mul_le_mul_left a (Nat.succ_le_of_lt gt)
  rw [Nat.mul_succ] at this;omega

theorem inject {n:Nat} {f:Nat→Nat} (diff:UniqueDifferences n f)
    (li:i<n) (lj:j<n) (eq:f i=f j) : i=j:=by
  have:=diff li lj li li (by omega)
  omega

variable (G:Grid)

def point (r c:Nat) := 3*(G.scale*G.rowMark r+G.colMark c)

def valid (x:Nat) :=
  ∃r c,r<G.rows ∧ c<G.cols ∧ (c=0 ∨ G.edge r c) ∧ x=G.point r c

theorem point_inj (li:i<G.rows) (lj:j<G.rows) (lk:k<G.cols) (ll:l<G.cols)
    (eq:G.point i k=G.point j l) : i=j ∧ k=l:=by
  unfold point at eq
  have:=G.wide k lk
  have:=G.wide l ll
  obtain ⟨e,f⟩:=split (show G.scale*G.rowMark i+G.colMark k=
    G.scale*G.rowMark j+G.colMark l by omega) (by omega) (by omega)
  exact ⟨inject G.rowDiff li lj e,inject G.colDiff lk ll f⟩

theorem point_gap (ne:G.point i k≠G.point j l) :
    G.point i k + 3 ≤ G.point j l ∨ G.point j l + 3 ≤ G.point i k:=by
  unfold point at *
  omega

/-- Equality of two differences decodes both component differences.
    Nothing about complete lists is assumed here. -/
theorem component_points {r' s' u' v':Nat}
    (lr:r<G.rows) (ls:s<G.rows) (lr':r'<G.rows) (ls':s'<G.rows)
    (lu:u<G.cols) (lv:v<G.cols) (lu':u'<G.cols) (lv':v'<G.cols)
    (eq:G.point r u+G.point s' v'=G.point r' u'+G.point s v) :
    ((r=s ∧ r'=s') ∨ (r=r' ∧ s=s')) ∧
    ((u=v ∧ u'=v') ∨ (u=u' ∧ v=v')):=by
  have:=G.wide u lu
  have:=G.wide v lv
  have:=G.wide u' lu'
  have:=G.wide v' lv'
  unfold point at eq
  have add:G.scale*(G.rowMark r+G.rowMark s')+(G.colMark u+G.colMark v')=
      G.scale*(G.rowMark r'+G.rowMark s)+(G.colMark u'+G.colMark v):=by
    rw [Nat.mul_add,Nat.mul_add];omega
  obtain ⟨m,n⟩:=split add (by omega) (by omega)
  exact ⟨G.rowDiff lr ls lr' ls' m,G.colDiff lu lv lu' lv' n⟩

noncomputable section
open Classical

/-- Coordinate names at valid positions.  The choice has a unique result
    by point_inj. Nothing about a coordinate at an invalid position is used. -/
def row (x:Nat) := if h:G.valid x then h.choose else 0
def col (x:Nat) := if h:G.valid x then h.choose_spec.choose else 0

def hit (x v:Nat) := v<G.cols ∧ v≠0 ∧ G.edge (G.row x) v

def frame : Board where
  valid := G.valid
  anchor := fun x=>decide (G.col x=0 ∧ ∃v,G.hit x v)
  hit := G.hit
  choose := by
    intro x _ h
    exact (of_decide_eq_true h).2

theorem anchor_iff : G.frame.anchor x=true ↔ G.col x=0 ∧ ∃v,G.hit x v:=by
  simp only [frame,decide_eq_true_eq]

theorem info (hx:G.valid x) :
    G.row x<G.rows ∧ G.col x<G.cols ∧ (G.col x=0 ∨ G.edge (G.row x) (G.col x)) ∧
    x=G.point (G.row x) (G.col x):=by
  rw [row,col,dite_eq_left hx,dite_eq_left hx]
  exact hx.choose_spec.choose_spec

theorem coordinates (lr:r<G.rows) (lu:u<G.cols) (allowed:u=0 ∨ G.edge r u) :
    G.row (G.point r u)=r ∧ G.col (G.point r u)=u:=by
  have h:G.valid (G.point r u):=⟨_,_,lr,lu,allowed,rfl⟩
  obtain ⟨a,b,_,eq⟩:=G.info h
  exact G.point_inj a lr b lu eq.symm

theorem same (hx:G.valid x) (hy:G.valid y) (rr:G.row x=G.row y)
    (cc:G.col x=G.col y) : x=y:=by
  have a:=(G.info hx).2.2.2
  rw [rr,cc] at a
  exact a.trans (G.info hy).2.2.2.symm

theorem component (hx:G.valid x) (hy:G.valid y) (hz:G.valid z) (ht:G.valid t)
    (eq:x+t=z+y) :
    ((G.row x=G.row y ∧ G.row z=G.row t) ∨
      (G.row x=G.row z ∧ G.row y=G.row t)) ∧
    ((G.col x=G.col y ∧ G.col z=G.col t) ∨
      (G.col x=G.col z ∧ G.col y=G.col t)):=by
  obtain ⟨rx,cx,_,ex⟩:=G.info hx
  obtain ⟨ry,cy,_,ey⟩:=G.info hy
  obtain ⟨rz,cz,_,ez⟩:=G.info hz
  obtain ⟨rt,ct,_,et⟩:=G.info ht
  exact G.component_points rx ry rz rt cx cy cz ct (by omega)

theorem nonzero (hx:G.valid x) (ne:G.col x≠0) : G.hit x (G.col x):=by
  obtain ⟨_,co,edge,_⟩:=G.info hx
  exact ⟨co,ne,edge.resolve_left ne⟩

theorem shift_hit (rr:G.row x=G.row y) (p:G.hit x v) : G.hit y v:=by
  exact ⟨p.1,p.2.1,rr ▸ p.2.2⟩

theorem star_point (co:G.col x=0) (p:G.hit x v) :
    G.frame.anchor x=true ∧ G.frame.hit x v:=
  ⟨G.anchor_iff.mpr ⟨co,_,p⟩,p⟩

theorem unique (hx:G.valid x) (hy:G.valid y) (ne:G.row x≠G.row y)
    (xu:G.hit x u) (yu:G.hit y u) (xv:G.hit x v) (yv:G.hit y v) : u=v:=
  G.simple (G.info hx).1 (G.info hy).1 ne xu.1 xv.1 xu.2.1 xv.2.1
    xu.2.2 yu.2.2 xv.2.2 yv.2.2

end
#print axioms point_inj
#print axioms component
#print axioms unique
end Grid
end Single
