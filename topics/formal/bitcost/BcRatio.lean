import BcOptimum
namespace WordBits
set_option maxHeartbeats 2000000
variable {k:Nat}

/-- Compare with a *true* minimum over every graph satisfying the same
    w-bit default domain, with no word-count bound at all. -/
theorem ratio (hk:6≤k) :
    let a:=start k
    let n:=input k
    let w:=width k
    let T:=targets a k
    w<n ∧ Beats w k 1 T (units n) ∧
    (∃l:Net, Best w T (units n) l) ∧
    ∀l:Net, Best w T (units n) l →
      k<l.length ∧ (k:Int)*(n+1)≤total (units n) l ∧
      (2*k-5:Int)*total (units n) l < (k:Int)*baseline a k n ∧
      baseline a k n<2*total (units n) l := by
  obtain ⟨v,hn,b,z⟩:=limits hk
  obtain ⟨s,g⟩:=both v.large b
  have inv:= (ordinary_width hk).2 _ (unit_ok _)
  have pos:∀q:Net,Solves q (targets (start k) k)→Fits q (width k)→0≤total (units (input k)) q:=by
    intro q sol fit
    rw [←no_clip hn (Nat.le_of_lt z) sol.1 fit]
    exact clips_nn _ _ _
  refine ⟨z,inv,attain pos g.1 g.2.1,?_⟩
  intro l best
  have hi:=best.2.2 _ g.1 g.2.1
  have seek:baseline (start k) k (input k)<2*total (units (input k)) l:=
    strict_two hn (Nat.le_of_lt z) v b (by omega) best.1 best.2.1
  have more:k<l.length:=by
    obtain ⟨_,_,_,_,_,t,_,_,_,ok,fit,_,_,cx⟩:=inv
    have le:=best.2.2 t ok fit
    by_cases sm:l.length≤k
    · have:=(cx _ best.1 sm).2
      omega
    omega
  have low:=(nearly_two hk (unit_ok _) s.1 (Nat.le_of_eq s.2.2)).2
  rw [short_cost hn v.large] at low
  have win:=Int.mul_le_mul_of_nonneg_left hi (show 0≤(2*k-5:Int) by omega)
  exact ⟨more,regardless hn (Nat.le_of_lt z) v best.1 best.2.1,Int.lt_of_le_of_lt win low,seek⟩

#print axioms ratio
#print axioms no_word_optimum
#print axioms regardless
#print axioms strict_two
#print axioms safe_unbounded
#print axioms example16
end WordBits
