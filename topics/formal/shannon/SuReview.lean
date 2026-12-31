import SuPacking
import SuCompile

/-!
Positive odd SCM, finite bound (3). A program is an explicit list of
binary gates in reverse topological order. The size inequality is doubled
to avoid rounding. The parameter b need not divide w, and L need not
divide the number of digits. Zero is outside the claim.
-/
namespace Shift.Positive

def ceilQuot (n k : Nat) : Nat := (n+k-1)/k

theorem cover {k : Nat} (hk : 0 < k) (n : Nat) : n ≤ ceilQuot n k * k := by
  have eq := Nat.mod_add_div (n+k-1) k
  have hi := Nat.mod_lt (n+k-1) hk
  rw [Nat.mul_comm k] at eq
  unfold ceilQuot
  omega

/-- All live and table gates lie below the target, with no shift exceeding w-1. -/
theorem Legal.physical {x w : Nat} {a : List Gate} (ok : Legal x a) (hw : x < 2^w) :
    ∀ g ∈ a, 0 < g.shift ∧ g.shift < w ∧ g.val % 2 = 1 ∧
      g.val ≤ x ∧ 2^g.shift*g.high ≤ x := by
  induction ok with
  | empty => simp
  | @step a g h hl hh p bd ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | mem
    · have alim : 2^k.shift*k.high ≤ x := Nat.le_trans (Nat.le_add_left _ _) bd
      have shift : 2^k.shift < 2^w := Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (by have := hh.1; omega)) alim) hw
      exact ⟨p,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp shift,
        odd_join _ _ _ hl.1 p,bd,alim⟩
    · exact ih _ mem

/-- Finite form using any number N of slots and C of windows that suffice. -/
theorem upper_slots {x b L N C : Nat} (odd : x % 2 = 1) (hb : 0 < b) (hL : 0 < L)
    (slots : x < 2^(b*N)) (windows : N ≤ C*L) :
    ∃ a : List Gate, Legal x a ∧ Has a x ∧
      2*(a.length+3) ≤ 2^b + N + (2^b-1)*C + 2*L := by
  obtain ⟨l,pack,eq⟩ := pair_digits (b:=b) hL 0 N x slots
  simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul] at eq
  have nonempty : l ≠ [] := by
    intro h
    rw [h,total_nil] at eq
    omega
  obtain ⟨a,ok,len,tab⟩ := initial odd hb
  have tags : ∀ e ∈ l, e.tag ≤ L-1 := by
    intro e he
    have := pack.loc e he
    omega
  obtain ⟨c,okc,_,price,wire⟩ :=
    compile (L-1) hb ok tab pack.digits pack.distinct nonempty (Nat.le_of_eq eq) tags
  rw [eq] at wire
  have paid := pack.count
  have rest := pack.leftovers hL C windows
  exact ⟨c,okc,wire.exit odd,by omega⟩

/-- Exact inequality (3) with N = ceil(w/b) and C = ceil(N/L).
The bound counts all gates, including the initial table. -/
theorem upper {x w b L : Nat} (odd : x % 2 = 1) (hw : x < 2^w)
    (hb : 0 < b) (hL : 0 < L) :
    ∃ a : List Gate, Legal x a ∧ Has a x ∧
      2*(a.length+3) ≤ 2^b + ceilQuot w b + (2^b-1)*ceilQuot (ceilQuot w b) L + 2*L := by
  apply upper_slots odd hb hL _ (cover hL _)
  have le := cover hb w
  rw [Nat.mul_comm] at le
  exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) le)

#print axioms upper
#print axioms Legal.physical

end Shift.Positive
