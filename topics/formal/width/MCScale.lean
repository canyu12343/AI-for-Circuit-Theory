import Circuit

/- Sign and scale normalization for exact binary operations. -/
namespace Safe.Dyad
open Gap
variable {a b c u v z : Int} {p q r : Nat}

def flip (s : Bool) (x : Int) := if s then -x else x

theorem flip_mul (s : Bool) (x y : Int) : flip s (x*y) = x*flip s y := by
  cases s <;> simp [flip,Int.mul_neg]

theorem flip_product (s : Bool) (x y : Int) : flip s (x*y) = flip s x*y := by
  cases s <;> simp [flip,Int.neg_mul]

theorem flip_add (s : Bool) (x y : Int) : flip s (x+y)=flip s x+flip s y := by
  cases s <;> simp [flip] <;> omega

theorem flip_abs (s : Bool) (x : Int) : (flip s x).natAbs=x.natAbs := by
  cases s <;> simp [flip]

theorem flip_pm (s : Bool) (x : Int) : flip s x=x ∨ flip s x= -x := by
  cases s <;> simp [flip]

/-- Two scaled representatives add with chosen signs to a third one. -/
def Eqn (u v z : Int) (s t : Bool) (p q r : Nat) :=
  2^p * flip s u + 2^q * flip t v=2^r*z

theorem gate_eqn (g : Gate a b c) :
    ∃ s t p q r, Eqn a b c s t p q r := by
  rcases g with ⟨p,_,e|e|e⟩|⟨q,_,e|e|e⟩|⟨r,_,e|e|e⟩
  · exact ⟨false,true,p,0,0,by simp [Eqn,flip];omega⟩
  · exact ⟨true,false,p,0,0,by simp [Eqn,flip,Int.mul_neg];omega⟩
  · exact ⟨false,false,p,0,0,by simp [Eqn,flip];omega⟩
  · exact ⟨true,false,0,q,0,by simp [Eqn,flip];omega⟩
  · exact ⟨false,true,0,q,0,by simp [Eqn,flip,Int.mul_neg];omega⟩
  · exact ⟨false,false,0,q,0,by simp [Eqn,flip];omega⟩
  · exact ⟨false,false,0,0,r,by simp [Eqn,flip];omega⟩
  · exact ⟨false,true,0,0,r,by simp [Eqn,flip];omega⟩
  · exact ⟨true,false,0,0,r,by simp [Eqn,flip];omega⟩

theorem eqn_lift (g : Gate a b c) (ha : u=2^p*a) (hb : v=2^q*b) :
    ∃ s t i j k, Eqn u v c s t i j k := by
  obtain ⟨s,t,i,j,k,h⟩ := gate_eqn g
  refine ⟨s,t,i+q,j+p,k+p+q,?_⟩
  unfold Eqn at *
  rw [ha,hb,flip_mul,flip_mul]
  simp only [Int.pow_add]
  grind

theorem pow_ne (p : Nat) : (2:Int)^p ≠ 0 := Int.pow_ne_zero (by decide)
theorem pow_pos (p : Nat) : (0:Int)<2^p := Int.pow_pos (by decide)
theorem pow_le {p q : Nat} (h : p≤q) : (2:Int)^p≤2^q := by
  rcases Nat.eq_or_lt_of_le h with rfl|lt
  · exact Int.le_refl _
  · exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) lt)

theorem odd_scale {a c : Int} (oc : IsOdd c) (e : 2^p*a=2^q*c) : ∃ k : Nat, a=2^k*c := by
  by_cases le : p≤q
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Int.pow_add,Int.mul_assoc] at e
    exact ⟨k,Int.eq_of_mul_eq_mul_left (pow_ne _) e⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt (by omega : q<p)
  rw [show q+k+1=q+(k+1) by omega,Int.pow_add,Int.mul_assoc] at e
  have aeq := Int.eq_of_mul_eq_mul_left (pow_ne _) e
  rw [Int.pow_succ,Int.mul_comm ((2:Int)^k),Int.mul_assoc] at aeq
  obtain ⟨z,hz⟩ := oc
  omega

def Tri (x y z : Int) := x=y+z ∨ y=x+z ∨ z=x+y

theorem Tri.swap (e : Tri a b c) : Tri b a c := by unfold Tri at *;omega
theorem Tri.rot (e : Tri a b c) : Tri c a b := by unfold Tri at *;omega
theorem Tri.unscale (e : Tri (2^p*a) (2^p*b) (2^p*c)) : Tri a b c := by
  unfold Tri at *
  simp only [←Int.mul_add,Int.mul_eq_mul_left_iff (pow_ne p)] at e
  exact e

theorem even_scaled {p : Nat} (h : 0<p) (a : Int) : ∃ z : Int, 2^p*a=2*z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤p from h)
  exact ⟨2^k*a,by rw [Int.pow_add,Int.pow_one,Int.mul_assoc]⟩

theorem Tri.first (oa : IsOdd a) (ob : IsOdd b) (oc : IsOdd c)
    (e : Tri a (2^q*b) (2^r*c)) : Gate a b c := by
  by_cases q0 : q=0
  · subst q
    rw [Int.pow_zero,Int.one_mul] at e
    by_cases r0 : r=0
    · subst r
      rw [Int.pow_zero,Int.one_mul] at e
      obtain ⟨_,_⟩ := oa
      obtain ⟨_,_⟩ := ob
      obtain ⟨_,_⟩ := oc
      unfold Tri at e
      omega
    exact .inr (.inr ⟨r,by omega,by unfold Tri at e;omega⟩)
  by_cases r0 : r=0
  · subst r
    rw [Int.pow_zero,Int.one_mul] at e
    exact .inr (.inl ⟨q,by omega,by unfold Tri at e;omega⟩)
  obtain ⟨_,_⟩ := oa
  obtain ⟨_,_⟩ := even_scaled (by omega : 0<q) b
  obtain ⟨_,_⟩ := even_scaled (by omega : 0<r) c
  unfold Tri at e
  omega

theorem Tri.min (oa : IsOdd a) (ob : IsOdd b) (oc : IsOdd c)
    (e : Tri (2^p*a) (2^q*b) (2^r*c)) (l : p≤q) (h : p≤r) : Gate a b c := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Int.pow_add,Int.pow_add,Int.mul_assoc ((2:Int)^p) _ b,
      Int.mul_assoc ((2:Int)^p) _ c] at e
  exact Tri.first oa ob oc e.unscale

theorem gate_rot (g : Gate c a b) : Gate a b c := by
  rcases g with e|e|e
  · exact .inr (.inr e)
  · exact .inl e.swap
  · exact .inr (.inl e.swap)

theorem Tri.gate (oa : IsOdd a) (ob : IsOdd b) (oc : IsOdd c)
    (e : Tri (2^p*a) (2^q*b) (2^r*c)) : Gate a b c := by
  rcases Nat.le_total p q with pq|qp
  · rcases Nat.le_total p r with pr|rp
    · exact Tri.min oa ob oc e pq pr
    exact gate_rot (Tri.min oc oa ob e.rot rp (by omega))
  rcases Nat.le_total q r with qr|rq
  · exact (Tri.min ob oa oc e.swap qp qr).swap
  exact gate_rot (Tri.min oc oa ob e.rot (by omega) rq)

#print axioms eqn_lift
#print axioms Tri.gate
end Safe.Dyad
