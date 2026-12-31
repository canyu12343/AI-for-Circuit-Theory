import DiActive

namespace Fixed.Quad.Local

variable {a b c i j k u v d : Nat} {x y z : Int}

def Tiny (x : Int) : Prop := x%2=1 ∧ -5≤x ∧ x≤5

theorem small_word (h : Placed a i x) (hi : i≤2) :
    x=0 ∨ ∃ k s, Tiny s ∧ x=2^k*s := by
  obtain ⟨p,⟨q,l,f,g,rfl⟩,rfl⟩ := h
  by_cases t : i=0
  · subst i
    unfold Power at f
    unfold Pole at g
    rw [Int.pow_zero] at f
    have two : q+l=0 ∨ q+l=2 ∨ q+l= -2 := by omega
    rcases two with e|e|e
    · left
      rw [e,Int.mul_zero]
    · right
      refine ⟨a+1,1,by unfold Tiny; decide,?_⟩
      rw [e,Int.mul_one,Int.pow_succ]
    right
    refine ⟨a+1,-1,by unfold Tiny; decide,?_⟩
    rw [e,Int.mul_neg,Int.mul_neg,Int.mul_one,Int.pow_succ]
  right
  have odd : (q+l)%2=1 := Binom.odd (i:=i) ⟨q,l,f,g,rfl⟩ (by omega)
  have le : (2:Int)^i≤4 := mono (j:=2) hi
  have pp := pos i
  refine ⟨a,q+l,?_,rfl⟩
  unfold Power at f
  unfold Pole at g
  unfold Tiny
  omega

private theorem tiny_pair (h : Pole x) (g : Tiny z) (t : Pole y)
    (e : x+z+2^k*y=0) : k≤2 := by
  by_cases le : k≤2
  · exact le
  have p : (8:Int) ≤ 2^k := mono (i:=3) (by omega)
  have q := t.pow k
  unfold Power at q
  unfold Pole at h
  unfold Tiny at g
  omega

private theorem small_residual (hx : Power u x) (hy : Power v y) (t : Tiny z)
    (e : x+y+2^k*z=0) : WithinGap u v 2 := by
  obtain ⟨s,g,rfl⟩ := hx.coeff
  obtain ⟨r,h,rfl⟩ := hy.coeff
  unfold WithinGap
  rcases tie3 g.odd h.odd t.1 e with ⟨_,_,_⟩|⟨_,_,f⟩|⟨_,_,f⟩
  · omega
  · have := tiny_pair g t h f
    omega
  · have := tiny_pair h t g f
    omega

private theorem high_same (hx : Power u x) (hy : Power v y) (hv : 5≤v)
    (lo : -12≤x+y) (up : x+y≤12) : u=v := by
  have vv : (32:Int)≤2^v := mono (i:=5) hv
  have uu := pos u
  unfold Power at hx hy
  rcases Nat.lt_trichotomy u v with lt|eq|lt
  · have q := mono (show u+1≤v from lt)
    rw [Int.pow_succ] at q
    omega
  · exact eq
  have q := mono (show v+1≤u from lt)
  rw [Int.pow_succ] at q
  omega

/-- The active words are the tied words, and the small word
    is at a strictly larger starting exponent. -/
private theorem active_pair (hu : 2<u) (hv : 2<v)
    (hx : Binom u x) (hy : Binom v y) (g : Tiny z) (hk : 0<k)
    (e : x+y+2^k*z=0) : WithinGap u v 2 := by
  obtain ⟨p,l,f,h,rfl⟩ := hx
  obtain ⟨q,m,t,s,rfl⟩ := hy
  by_cases eq : l+m=0
  · have a := small_residual f t g (k:=k) (by omega)
    unfold WithinGap at a ⊢
    omega
  have d1 := f.eight hu
  have d2 := t.eight hv
  have one : k=1 := by
    by_cases a : 2≤k
    · have d3 : (4:Int) ∣ 2^k*z := div_pow z (i:=2) a
      unfold Pole at h s
      omega
    omega
  rw [one,Int.pow_one] at e
  unfold Tiny at g
  unfold Pole at h s
  have a := f.near_one t hu hv (by omega) (by omega)
  unfold WithinGap
  omega

/-- The small word ties one active word. A shift by three or
    more on the other word would force three isolated powers
    into an impossible zero relation. -/
private theorem one_tied (hu : 2<u) (hv : 2<v)
    (hx : Binom u x) (hy : Binom v y) (g : Tiny z)
    (e : z+x+2^k*y=0) : WithinGap u v 2 := by
  obtain ⟨p,l,f,h,rfl⟩ := hx
  obtain ⟨q,m,t,s,rfl⟩ := hy
  rw [Int.mul_add] at e
  have shifted := t.scale k
  have low := s.pow k
  have d1 := f.eight hu
  have d2 := shifted.eight (by omega)
  have lim : k≤2 := by
    by_cases a : k≤2
    · exact a
    have d3 := low.eight (by omega)
    have small : z+l=0 := by
      unfold Tiny at g
      unfold Pole at h
      omega
    have tri := f.three shifted low (by omega)
    omega
  have bound : (2:Int)^k≤4 := mono (j:=2) lim
  have pk := pos k
  unfold Tiny at g
  unfold Pole at h
  have L : -4≤2^k*m ∧ 2^k*m≤4 := by
    unfold Power at low
    omega
  by_cases big : 5≤k+v
  · have := high_same f shifted big (by omega) (by omega)
    unfold WithinGap
    omega
  have z := f.near_one shifted hu (by omega) (by omega) (by omega)
  unfold WithinGap
  omega

theorem only_two (hu : 2<u) (hv : 2<v) (hx : Placed a u x) (hy : Placed b v y)
    (e : x+y=0) : u=v := by
  obtain ⟨s,p,rfl⟩ := hx
  obtain ⟨r,q,rfl⟩ := hy
  have w := (tie2 (p.odd (by omega)) (q.odd (by omega)) e).2
  obtain ⟨i,l,f,g,rfl⟩ := p
  obtain ⟨j,m,t,h,rfl⟩ := q
  unfold Pole at g h
  exact f.near_exact t hu (by omega) (by omega)

/-- The estimate two is stronger than the bound sixteen
    needed by the combinatorial counting argument. -/
theorem inactive (hi : i≤2) (hu : 2<u) (hv : 2<v)
    (hx : Placed a i x) (hy : Placed b u y) (hz : Placed c v z)
    (e : x+y+z=0) : WithinGap u v 2 := by
  rcases small_word hx hi with e0 | ⟨k,t,g,rfl⟩
  · have := only_two hu hv hy hz (by omega)
    unfold WithinGap
    omega
  obtain ⟨p,h,rfl⟩ := hy
  obtain ⟨q,f,rfl⟩ := hz
  rcases tie3 g.1 (h.odd (by omega)) (f.odd (by omega)) e with
      ⟨_,_,w⟩ | ⟨_,_,w⟩ | ⟨_,_,w⟩
  · exact one_tied hu hv h f g w
  · have p := one_tied hv hu f h g w
    unfold WithinGap at p ⊢
    omega
  · exact active_pair hu hv h f g (by omega) w

end Fixed.Quad.Local
