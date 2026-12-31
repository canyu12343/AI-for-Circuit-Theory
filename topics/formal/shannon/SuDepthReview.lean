import SuReview
import SuDepthGroups
import SuDepthFinish

/-!
Second result, with all gates explicitly timed. The individual minimum
unsigned depth is the least d with wt x ≤ 2^d. One extra level suffices
for the leading 1/2 size coefficient. This is a separate finite bound,
not a claim that the cost-only bound (3) has the same depth slack.
-/
namespace Shift.Positive

/-- A depth-D timed physical witness of cost at most the displayed budget. -/
def AtMost (x D : Nat) (a : Plan) : Prop :=
  Timed x a ∧ Ready a x D ∧ ∀ row ∈ a, row.2 ≤ D

theorem AtMost.forget {x D : Nat} {a : Plan} (h : AtMost x D a) :
    Legal x (a.map Prod.fst) ∧ Has (a.map Prod.fst) x := ⟨h.1.legal,h.2.1.has⟩

theorem AtMost.minimum {x D : Nat} {a : Plan} (h : AtMost x D a) :
    rank (wt x) ≤ D := rank_min (h.1.support h.2.1)

theorem trim {x d : Nat} {a : Plan} (ok : Timed x a) (h : Ready a x d) :
    AtMost x d (clip d a) ∧ (clip d a).length ≤ a.length := by
  exact ⟨⟨ok.clip d,h.clip (Nat.le_refl d),fun _ hr =>
    of_decide_eq_true (List.mem_filter.mp hr).2⟩, List.length_filter_le _ _⟩

theorem minimum_unsigned {x : Nat} (odd : x%2=1) :
    (∃ a, AtMost x (rank (wt x)) a) ∧
    ∀ d a, AtMost x d a → rank (wt x)≤d := by
  have lt : x < 2^(x.log2+1) := Nat.lt_log2_self
  obtain ⟨a,h,_,tab⟩ := timed_initial odd (Nat.zero_lt_succ x.log2)
  have ready := tab x odd lt (Nat.le_refl _)
  exact ⟨⟨_,(trim h ready).1⟩,fun _ _ t => t.minimum⟩

/-- A convenient budget with arbitrary covers N, C and any d with 2^d ≥ wt x. -/
theorem upper_timed_slots {x b L N C d : Nat} (odd : x % 2 = 1)
    (hb : 0<b) (hL : 0<L) (slots : x < 2^(b*N)) (windows : N ≤ C*L)
    (depth : wt x ≤ 2^d) :
    ∃ a : Plan, AtMost x (d+1) a ∧
      2*(a.length+2) ≤ 2^b + N + (2^b-1)*C + 2*((L-1)*(d+1)) := by
  obtain ⟨l,pack,eq,mass⟩ := weighted_pairs (b:=b) hL 0 N x slots
  simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul] at eq
  obtain ⟨a,ok,len,tab⟩ := timed_initial odd hb
  have tags : ∀ e ∈ l, e.tag ≤ L-1 := by
    intro e he
    have := pack.loc e he
    omega
  obtain ⟨c,r,time,_,price,bin,nd,_,val,room⟩ :=
    grouped (L-1) hb ok tab pack.digits pack.distinct (Nat.le_of_eq eq)
      (by rw [mass]; exact depth : total Entry.mass l ≤ 2^d) tags
  rw [eq] at val
  obtain ⟨f,tf,ready,last⟩ := finish (d:=d+1) time bin nd (Nat.le_of_eq val)
    (by rw [val]; exact odd) (by rw [Nat.pow_succ]; omega)
  rw [val] at ready
  obtain ⟨phys,le⟩ := trim tf ready
  have paid := pack.count
  have rest := pack.leftovers hL C windows
  exact ⟨_,phys,by omega⟩

/-- At most one level above the minimum for this particular odd target. -/
theorem upper_plus_one {x w b L : Nat} (odd : x%2=1) (hw : x<2^w)
    (hb : 0<b) (hL : 0<L) :
    ∃ a : Plan, AtMost x (rank (wt x)+1) a ∧
      2*(a.length+2) ≤ 2^b + ceilQuot w b + (2^b-1)*ceilQuot (ceilQuot w b) L +
        2*((L-1)*(rank (wt x)+1)) := by
  apply upper_timed_slots odd hb hL _ (cover hL _) (rank_spec _)
  have le := cover hb w
  rw [Nat.mul_comm] at le
  exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) le)

#print axioms minimum_unsigned
#print axioms upper_plus_one
#print axioms AtMost.forget

end Shift.Positive
