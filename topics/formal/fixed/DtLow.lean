import DtPowers

namespace Fixed.Two
variable {i j u v n w : Nat} {a b x y t : Int}

/-- A signed identity of two two-leaf words giving a nonunit target. -/
structure Match (i j u v n w : Nat) (a b x y t : Int) : Prop where
  al : Atom i a
  bl : Atom j b
  ax : Atom (i+u) x
  by' : Atom (j+v) y
  up : 0<u
  vp : 0<v
  target : Ask w t
  eq : x+a+(y+b)=2^n*t

namespace Match

theorem turn (h : Match i j u v n w a b x y t) : Match j i v u n w b a y x t :=
  ⟨h.bl,h.al,h.by',h.ax,h.vp,h.up,h.target,(Int.add_comm _ _).trans h.eq⟩

theorem least (h : Match i j u v n w a b x y t) (p : i<n) : i=j := by
  have hu:=h.up
  have hv:=h.vp
  have e:=h.eq
  rcases Nat.lt_trichotomy i j with z|z|z
  · have a0 := Int.dvd_sub (Int.dvd_sub (multiple t p)
      (Int.dvd_add (h.by'.div (by omega)) (h.bl.div z))) (h.ax.div (by omega))
    rw [←e,show x+a+(y+b)-(y+b)-x=a by omega] at a0
    exact (h.al.odd a0).elim
  · exact z
  have q : j<n := by omega
  have a0 := Int.dvd_sub (Int.dvd_sub (multiple t q)
    (Int.dvd_add (h.ax.div (by omega)) (h.al.div z))) (h.by'.div (by omega))
  rw [←e,show x+a+(y+b)-(x+a)-y=b by omega] at a0
  exact (h.bl.odd a0).elim

private theorem separated (g : Atom i x) (q : Atom j y)
    (small : -(2:Int)^i<2*(x+y) ∧ 2*(x+y)<2^i) : x+y=0 := by
  have z:=pos i
  have t:=pos j
  rcases Nat.lt_trichotomy i j with p|p|p
  · have := twice p
    unfold Atom at g q
    omega
  · subst j
    unfold Atom at g q
    omega
  have := twice p
  unfold Atom at g q
  omega

private theorem short_division (h : Match i i u v n w a b x y t) (n1 : n=i+1)
    (big : w+2<u) : False := by
  have g := h.target.one
  have p := (raised n h.target).1
  have q := (raised n h.target).2
  have r := four (i:=n+w) (j:=i+u) (by omega)
  have s := sixteen (i:=i) (j:=i+u) (by omega)
  have aa:=h.al.bounds
  have bb:=h.bl.bounds
  have e:=h.eq
  have z := separated h.ax h.by' (by omega)
  have f := Int.mul_lt_mul_of_pos_left h.target.big (pos n)
  rw [Int.mul_one] at f
  have := twice (i:=i) (j:=n) (by omega)
  omega

private theorem single_step (h : Match i i u 1 n w a b x y t) (en : i+2≤n)
    (big : w+2<u) : False := by
  have g := h.target.one
  have aa:=h.al.bounds
  have bb:=h.bl.bounds
  have b1:=h.by'.bounds
  have e:=h.eq
  have p:=pos i
  rw [Int.pow_succ] at b1
  by_cases n2 : n=i+2
  · have q:=raised n h.target
    have u1 := sixteen (i:=i) (j:=i+u) (by omega)
    have d := twice (i:=n+w) (j:=i+u) (by omega)
    have f:=h.ax
    unfold Atom at f
    omega
  have r : i+3≤n := by omega
  have v := Int.dvd_sub (multiple t r) (h.ax.div (by omega))
  rw [←e] at v
  have l := only_zero v (by rw [Int.pow_add];omega) (by rw [Int.pow_add];omega)
  exact h.ax.not_target h.target n (by omega)

theorem low (h : Match i j u v n w a b x y t) (p : i<n) (big : w+2<u) :
    i=j ∧ a+b=0 := by
  have e:=h.least p
  subst j
  refine ⟨rfl,?_⟩
  by_cases n1 : n=i+1
  · exact (h.short_division n1 big).elim
  have en : i+2≤n := by omega
  have vp:=h.vp
  by_cases v1 : v=1
  · subst v
    exact (h.single_step en big).elim
  have d := Int.dvd_sub (Int.dvd_sub (multiple t en) (h.ax.div (by omega)))
    (h.by'.div (by omega))
  rw [←h.eq,show x+a+(y+b)-x-y=a+b by omega] at d
  have aa:=h.al.bounds
  have bb:=h.bl.bounds
  have p0:=pos i
  exact only_zero d (by rw [Int.pow_add];omega) (by rw [Int.pow_add];omega)

#print axioms low
end Match
end Fixed.Two
