import SkDigitsDyadic

namespace Single
open Single.Dyadic

/-- A gate has two wires, two independent signs (true for +), two numerator
    shifts, and one common exact denominator shift.  The two wires may be
    the same.  Taking q=0 includes a shift on just one argument. -/
structure Gate where
  x : Nat
  y : Nat
  sx : Bool
  sy : Bool
  p : Nat
  q : Nat
  r : Nat

def Gate.correct (g:Gate) (a b z:Int) : Prop :=
  dot g.r*z = sign g.sx (dot g.p*a) + sign g.sy (dot g.q*b)

/-- Wire 0 supplies the constant 1.  Gate i has output wire i+1, so the
    physical gate labels on an n-gate circuit range from 0 to n-1.  Every
    parent is earlier and at a strictly smaller level.  Values are arbitrary
    integers. The equality `sound` entails exact division. -/
structure Circuit (n:Nat) where
  value : Nat → Int
  level : Nat → Nat
  gate : Nat → Gate
  value_zero : value 0 = 1
  level_zero : level 0 = 0
  left_index : ∀i,i<n → (gate i).x ≤ i
  right_index : ∀i,i<n → (gate i).y ≤ i
  left_level : ∀i,i<n → level (gate i).x < level (i+1)
  right_level : ∀i,i<n → level (gate i).y < level (i+1)
  sound : ∀i,i<n → (gate i).correct (value (gate i).x) (value (gate i).y) (value (i+1))

namespace Gate
variable {g:Gate} {a b z:Int} {u v:Raw}

def dx (g:Gate) : Int := (g.p:Int)-g.r
def dy (g:Gate) : Int := (g.q:Int)-g.r

/-- Expansion in left-to-right order, keeping path shifts as signed integers. -/
def mix (g:Gate) (u v:Raw) : Raw :=
  move g.sx g.dx u ++ move g.sy g.dy v

theorem mix_length (g:Gate) (u v:Raw) :
    (g.mix u v).length=u.length+v.length:=by
  rw [mix,List.length_append,move_length,move_length]

theorem scaled (h:g.correct a b z) (k:Nat) :
    sign g.sx (dot (k+g.p)*a) + sign g.sy (dot (k+g.q)*b) = dot (k+g.r)*z:=by
  rw [dot_add,dot_add,dot_add,Int.mul_assoc,Int.mul_assoc,Int.mul_assoc,
    sign_mul g.sx (dot k),sign_mul g.sy (dot k),←Int.mul_add,h]

theorem mix_value (h:g.correct a b z) (x:Value u a) (y:Value v b) :
    Value (g.mix u v) z:=by
  obtain ⟨i,hx⟩:=x
  obtain ⟨j,hy⟩:=y
  refine ⟨i+j+g.r,?_⟩
  intro k hk
  let t:=k-g.r
  have level:k=t+g.r:=by unfold t;omega
  have l:g.dx+k=↑(t+g.p):=by unfold dx;omega
  have r:g.dy+k=↑(t+g.q):=by unfold dy;omega
  obtain ⟨ux,vx⟩:=hx (t+g.p) (by omega)
  obtain ⟨uy,vy⟩:=hy (t+g.q) (by omega)
  constructor
  · rw [mix,valid_append,valid_move,valid_move,l,r]
    exact ⟨ux,uy⟩
  rw [mix,clear_append,clear_move,clear_move,l,r,vx,vy,level]
  exact scaled h t
end Gate

namespace Circuit
variable {n i D:Nat}

/-- A deterministic expansion for every physical output.  The branch
    above the circuit domain is irrelevant to all correctness lemmas. -/
def expand (c:Circuit n) : Nat → Raw
  | 0 => [(true,0)]
  | i+1 =>
    if _hi:i<n then
      (c.gate i).mix (expand c (c.gate i).x) (expand c (c.gate i).y)
    else []
termination_by j => j
decreasing_by
  · exact Nat.lt_succ_of_le (c.left_index i _hi)
  · exact Nat.lt_succ_of_le (c.right_index i _hi)

theorem expand_zero (c:Circuit n) : c.expand 0=[(true,0)]:=by rw [expand]

theorem expand_step (c:Circuit n) (hi:i<n) :
    c.expand (i+1)=(c.gate i).mix (c.expand (c.gate i).x) (c.expand (c.gate i).y):=by
  rw [expand,dite_eq_left hi]

theorem expand_value (c:Circuit n) (hi:i≤n) :
    Value (c.expand i) (c.value i):=by
  induction i using Nat.strongRecOn with
  | ind i ih=>
    cases i with
    | zero=>rw [expand_zero,c.value_zero];exact value_root
    | succ i=>
      have low : i<n:=by omega
      have x:=c.left_index i low
      have y:=c.right_index i low
      rw [expand_step c low]
      exact Gate.mix_value (c.sound i low)
        (ih _ (Nat.lt_succ_of_le x) (by omega)) (ih _ (Nat.lt_succ_of_le y) (by omega))

theorem expand_count (c:Circuit n) (hi:i≤n) (d:c.level i≤D) :
    (c.expand i).length≤2^D:=by
  induction D generalizing i with
  | zero=>
    cases i with
    | zero=>rw [expand_zero];decide
    | succ i=>have:=c.left_level i (by omega);omega
  | succ D ih=>
    cases i with
    | zero=>rw [expand_zero];exact Nat.two_pow_pos _
    | succ i=>
      have low:i<n:=by omega
      have x:=c.left_index i low
      have y:=c.right_index i low
      have left:=ih (i:=(c.gate i).x) (by omega) (by have:=c.left_level i low;omega)
      have right:=ih (i:=(c.gate i).y) (by omega) (by have:=c.right_level i low;omega)
      rw [expand_step c low,Gate.mix_length,Nat.pow_succ]
      omega

theorem minimum_depth (c:Circuit n) (hi:i≤n) {t:List Nat}
    (ht:t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i)) (len:t.length=2^D)
    (eq:c.value i=ds t) : D≤c.level i:=by
  have u:=c.expand_value hi
  rw [eq] at u
  have lo:=Dyadic.weight ht u
  have high:=c.expand_count hi (Nat.le_refl _)
  by_cases low:c.level i<D
  · have:=Nat.pow_lt_pow_of_lt (by decide:1<2) low
    omega
  omega

#print axioms expand_value
#print axioms minimum_depth
end Circuit
end Single
