import DtLow

namespace Fixed.Two
variable {i j u v n w : Nat} {a b x y t : Int}

/-- The unordered distance of two positions in the exponent line. -/
def delta (i j : Nat) := i-j+(j-i)

theorem delta_symm (i j : Nat) : delta i j=delta j i := Nat.add_comm _ _

def Binary (t : Int) (d : Nat) := t=2^d+1 ∨ t=2^d-1

theorem Binary.bound (q : Binary t i) (h : Ask w t) : i≤w := by
  by_cases r : w<i
  · have := twice r
    have := h.fit
    have := pos w
    unfold Binary at q
    omega
  omega

private theorem two_terms (g : Atom i x) (q : Atom j y)
    (h : Ask w t) (e : x+y=2^n*t) (z : i<j) : Binary t (delta i j) := by
  have a:=g.first q h e z
  subst n
  have p:=pos i
  have f:=(raised i h).1
  have r:=twice z
  have y0 : y=(2:Int)^j := by
    have := g.bounds
    unfold Atom at q
    omega
  have ee : 2^j=(2:Int)^i*2^delta i j := by
    rw [←Int.pow_add,show i+delta i j=j by unfold delta;omega]
  rw [y0,ee] at e
  rcases g with rfl|rfl
  · left
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
    rw [Int.mul_add,Int.mul_one]
    omega
  right
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
  rw [Int.mul_sub,Int.mul_one]
  omega

theorem binary_of_two (g : Atom i x) (q : Atom j y)
    (h : Ask w t) (e : x+y=2^n*t) :
    0<delta i j ∧ Binary t (delta i j) := by
  rcases Nat.lt_trichotomy i j with z|z|z
  · exact ⟨by unfold delta;omega,two_terms g q h e z⟩
  · subst j
    have y0 := (raised n h).1
    have v : Atom (i+1) (x+y) := by
      have := pos i
      unfold Atom at *
      rw [Int.pow_succ]
      omega
    exact (v.not_target h n e).elim
  rw [delta_symm]
  exact ⟨by unfold delta;omega,two_terms q g h ((Int.add_comm _ _).trans e) z⟩

namespace Match

private theorem high_zero (h : Match i j u v n w a b x y t) (r : n≤i)
    (big : w+2<u) :
    -2^(i+u)<4*(x+y+b) ∧ 4*(x+y+b)<2^(i+u) := by
  have p:=raised n h.target
  have q:=h.al.bounds
  have k:=h.target.one
  have d:=eight (i:=n+w) (j:=i+u) (by omega)
  have f:=sixteen (i:=i) (j:=i+u) (by omega)
  have e:=h.eq
  have := pos i
  omega

theorem high (h : Match i j u v n w a b x y t) (r : n≤i)
    (big : w+2<u) : i+u=j+v ∧ x+y=0 := by
  have p := h.high_zero r big
  have hv:=h.vp
  have w0:=pos (i+u)
  by_cases z : i+u≤j
  · have l:=Int.dvd_add (Int.dvd_add (h.ax.div (Nat.le_refl _))
      (h.by'.div (by omega))) (h.bl.div z)
    have f := only_zero l (by omega) (by omega)
    have e:=h.eq
    exact (h.al.not_target h.target n (by omega)).elim
  have aa:=h.ax
  have bb:=h.by'
  have ab:=h.bl.bounds
  have l:=twice (i:=j) (j:=i+u) (by omega)
  rcases Nat.lt_trichotomy (i+u) (j+v) with d|d|d
  · have := twice d
    have := h.ax.bounds
    unfold Atom at bb
    omega
  · refine ⟨d,?_⟩
    rw [←d] at bb
    unfold Atom at aa bb
    omega
  have := four (i:=j) (j:=i+u) (by omega)
  have := twice d
  have := bb.bounds
  unfold Atom at aa
  omega

def Aligned (i j u v : Nat) (a b x y : Int) : Prop :=
  (i=j ∧ a+b=0) ∨ (i+u=j+v ∧ x+y=0)

/-- Compression only needs to preserve the distance between the two
    parental gaps. A nontrivial long gap always entails a binary target. -/
theorem long (h : Match i j u v n w a b x y t) (big : w+2<u ∨ w+2<v) :
    Aligned i j u v a b x y ∧ 0<delta u v ∧ Binary t (delta u v) := by
  have align : Aligned i j u v a b x y := by
    rcases big with z|z
    · rcases Nat.lt_or_ge i n with d|d
      · exact .inl (h.low d z)
      exact .inr (h.high d z)
    rcases Nat.lt_or_ge j n with d|d
    · have := h.turn.low d z
      exact .inl (by omega)
    have := h.turn.high d z
    exact .inr (by omega)
  refine ⟨align,?_⟩
  have e:=h.eq
  rcases align with ⟨q,g⟩|⟨q,g⟩
  · have a0 := binary_of_two h.ax h.by' h.target (n:=n) (by omega)
    rwa [show delta u v=delta (i+u) (j+v) by unfold delta;omega]
  have a0 := binary_of_two h.al h.bl h.target (n:=n) (by omega)
  rwa [show delta u v=delta i j by unfold delta;omega]

#print axioms long
end Match
end Fixed.Two
