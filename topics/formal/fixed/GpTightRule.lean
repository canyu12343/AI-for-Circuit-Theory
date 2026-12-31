import GpRun

namespace Fixed.Tri
open Build

/-- An ordinary gate on positive odd labels with simultaneous caps
    on left shifts and exact right shifts, respectively. -/
structure ShiftBox (w r : Nat) (x y z : Int) : Prop where
  real : RealGate x y z
  law : ∃ a b : Nat, a≤w ∧ b≤r ∧ (EqAt a b x y z ∨ EqAt a b y x z)

namespace Tight
variable {x y z : Int} {p w r : Nat}

theorem includeAt (a : AtShift p x y z) (h : p≤w) : ShiftBox w r x y z :=
  ⟨a.real,p,0,h,Nat.zero_le _,a.law⟩

theorem includeCap (a : ShiftCap w x y z) : ShiftBox w r x y z := by
  obtain ⟨p,h,g⟩ := a
  exact includeAt g h

theorem divide {b : Nat} (ox : Odd x) (oy : Odd y) (oz : Odd z)
    (h : b≤r) (eq : x-y=2^b*z ∨ y-x=2^b*z) : ShiftBox w r x y z := by
  have e : EqAt 0 b x y z := by
    unfold EqAt
    rw [Int.pow_zero,Int.one_mul]
    exact .inr eq
  exact ⟨⟨ox,oy,oz,.inl ⟨0,b,e⟩⟩,0,b,Nat.zero_le _,h,.inl e⟩

theorem power_le {u y : Nat} (h : u+3≤y) : (2:Int)^u*8≤2^y := by
  have a := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) h)
  rw [Int.natCast_pow,Int.natCast_pow,Int.pow_add] at a
  exact a

theorem power_even {a : Nat} (h : 0<a) : (2:Int)∣2^a := by
  simpa using even_shift 1 a h

theorem fits_of_upper {z : Int} {v : Nat} (p : 0<z) (q : z<2^v) : Fits v z := by
  have h : (↑((2:Nat)^v):Int) = 2^v := Int.natCast_pow 2 v
  unfold Fits
  omega

theorem two_bits {u v y : Nat} (pu : 0<u) (pv : 0<v)
    (hu : u+3≤y) (hv : v+3≤y) {n : Int}
    (eq : n=F y+2^u+2^v ∨ n=F y-2^u-2^v) : Odd n ∧ Fits (y+1) n := by
  have a := power_le hu
  have b := power_le hv
  have x : (0:Int)<2^u := Int.pow_pos (by decide)
  have z : (0:Int)<2^v := Int.pow_pos (by decide)
  have f := power_even (show 0<y by omega)
  have g := power_even pu
  have h := power_even pv
  unfold F at eq
  have p : 0<n := by omega
  have q := fits_of_upper (v:=y+1) p (by rw [Int.pow_succ];omega)
  exact ⟨⟨p,by omega⟩,q⟩

theorem f_fit {j : Nat} (h : 0<j) : Fits (j+1) (F j) := by
  apply fits_of_upper (Provide.first h).out.pos
  have u : (1:Int)<2^j := by
    rw [←Int.pow_zero (2:Int)]
    exact Int.pow_lt_pow_of_lt (by decide) h
  rw [Int.pow_succ,F]
  omega

theorem neg_fit {j : Nat} (h : 0<j) : Fits j (Provide.negTail j) :=
  fits_of_upper (Provide.minus h).real.out.pos (by unfold Provide.negTail;omega)

#print axioms two_bits
end Tight
end Fixed.Tri
