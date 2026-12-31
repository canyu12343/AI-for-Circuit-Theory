import GaAsk
namespace Fixed.Tri
variable {m i j n l : Nat}

private theorem band0 (a : n+d m i=s m i) :
    n+(24*Q)*(i/2) = (886+400*m)*Q+(16*Q)*(i%2) := by
  unfold d s Q at *
  omega

private theorem band1 (a : n+d m i=s m i+h m i) :
    n+(22*Q)*(i/2) = (1386+700*m)*Q+(17*Q)*(i%2) := by
  unfold d s h Q at *
  omega

private theorem separate {D b c : Nat} (big : c+128<b) (small : 128<c)
    (a : n+b*(i/2)=D+c*(i%2)) (d : l+b*(j/2)=D+c*(j%2))
    (h1 : n≤l+128) (h2 : l≤n+128) : i=j := by
  have e : c*(i%2)≤c := by
    simpa using Nat.mul_le_mul_left c (show i%2≤1 by omega)
  have f : c*(j%2)≤c := by
    simpa using Nat.mul_le_mul_left c (show j%2≤1 by omega)
  have g : i/2=j/2 := by
    rcases Nat.lt_trichotomy (i/2) (j/2) with p|p|p
    · have q := Nat.mul_le_mul_left b p
      rw [Nat.mul_succ] at q
      omega
    · exact p
    have q := Nat.mul_le_mul_left b p
    rw [Nat.mul_succ] at q
    omega
  rw [g] at a
  rcases Nat.mod_two_eq_zero_or_one i with u|u <;>
    rcases Nat.mod_two_eq_zero_or_one j with v|v <;>
      rw [u] at a <;> rw [v] at d <;> simp only [Nat.mul_one,Nat.mul_zero] at a d <;> omega

theorem geo_cross0 (a : n+d m i=s m i) (b : l+d m j=s m j)
    (h1 : n≤l+128) (h2 : l≤n+128) : i=j :=
  separate (by decide) (by decide) (band0 a) (band0 b) h1 h2

theorem geo_cross1 (a : n+d m i=s m i+h m i) (b : l+d m j=s m j+h m j)
    (h1 : n≤l+128) (h2 : l≤n+128) : i=j :=
  separate (by decide) (by decide) (band1 a) (band1 b) h1 h2

end Fixed.Tri
