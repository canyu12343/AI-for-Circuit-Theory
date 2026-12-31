import FcRadix
namespace FanIn

/-- The rational a/b dominates log base g of g/(g-1).
    This is entirely an inequality between integer powers. -/
def Slope (g a b : Nat) : Prop :=
  0 < b ∧ a ≤ b ∧ g^b ≤ g^a*(g-1)^b

variable {g n m a b k : Nat}

theorem Slope.power (h : Slope g a b) (hg : 3 ≤ g) (k : Nat) :
    g^((k+1)*b-a) ≤ (radix g k)^b := by
  have hab := h.2.1
  have h₁ : a ≤ (k+1)*b := by rw [Nat.succ_mul]; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=a) (by omega : 0<g))
  rw [← Nat.pow_add,Nat.add_sub_of_le h₁,Nat.succ_mul,Nat.add_comm (k*b),Nat.pow_add]
  rw [radix,Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h.2.2

theorem radix_cap (_hg : 3 ≤ g) (k : Nat) : radix g k ≤ g^(k+1) := by
  rw [radix,Nat.pow_succ,Nat.mul_comm (g^k)]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- With V=(k+1)b-a, the paid gates beyond the information in m
    cost at most a*m/V plus a digit dictionary and a boundary term. -/
theorem weighted_cap (h : Slope g a b) (hg : 3 ≤ g) (k : Nat)
    (hn : 0<n) (size : n < g^(m+1)) :
    ∃ c, Builds g n c ∧
     ((k+1)*b-a)*(c-m) ≤ ((k+1)*b-a)*radix g k + a*m + (k+1)*b := by
  obtain ⟨s,lo,bd⟩ := radix_bound hg k hn
  let V := (k+1)*b-a
  have low := Nat.pow_le_pow_left (h.power hg k) s
  rw [← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm b s,Nat.pow_mul (radix g k)] at low
  have hi := Nat.le_trans low (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_le_of_lt lo size)) b)
  rw [← Nat.pow_mul] at hi
  have le : V*s ≤ (m+1)*b := (Nat.pow_le_pow_iff_right (by omega : 1<g)).mp hi
  have eq : V+a=(k+1)*b := Nat.sub_add_cancel
    (by have := h.2.1; rw [Nat.succ_mul]; omega)
  refine ⟨_,bd,?_⟩
  change V*(radix g k+(k+1)*s-m) ≤ V*radix g k + a*m + (k+1)*b
  have l := Nat.mul_le_mul_left (k+1) le
  have e₁ : (k+1)*(V*s) = V*((k+1)*s) := by ac_rfl
  have e₂ : (k+1)*((m+1)*b) = V*m + a*m + (k+1)*b := by
    rw [← Nat.add_mul V,eq, Nat.succ_mul m,Nat.mul_add]
    congr 1
    ac_rfl
  rw [Nat.mul_sub,Nat.mul_add]
  omega

end FanIn
