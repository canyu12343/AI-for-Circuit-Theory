import GcMagnitude
import GcHeight
import GpTightMenu

namespace Fixed.Tri
open Ratios Low Build Provide
variable {m i a b w : Nat} {N : Net} {v : Int}

/-- A single gate on 1 has absolute value at most 2^a+1 when its
    left shift is a. The exact right division may have any distance. -/
theorem source_size (h : EqAt a b 1 1 v) : v.natAbs≤2^a+1 := by
  have ub : (2^b*v).natAbs≤2^a+1 := by
    have t : (↑((2:Nat)^a):Int)=2^a := Int.natCast_pow 2 a
    have p := Int.pow_pos (m:=a) (by decide : (0:Int)<2)
    unfold EqAt at h
    rw [Int.mul_one] at h
    omega
  rw [Int.natAbs_mul,Int.natAbs_pow] at ub
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) ub

theorem dist (g : N.Run Gate m) (ok : N.Has m)
    (hi : i≤m) (h : EqAt a b 1 1 (N.X i)) : optimal m i≤a := by
  have t := Nat.le_trans (peak g ok hi) (source_size h)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_succ_le_succ t)

theorem widths (g : N.Run Gate m) (ok : N.Has m)
    (hi : i≤m) (h : (N.X i).natAbs<2^w) : optimal m i+1≤w := by
  have := peak g ok hi
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)

/-- At every prefix i of this family the minimum possible absolute
    stored integer at the distinguished gate is exactly 2^E_i+1.
    For m ≥ 12 the whole circuit simultaneously attains the forced
    last storage and left-shift bounds. No outputs are preassigned. -/
theorem three (m : Nat) :
    (∀ N : Net,N.Run Gate m → N.Has m → ∀ i≤m,
        2^(optimal m i)+1≤(N.X i).natAbs ∧
        (∀ w,(N.X i).natAbs<2^w → optimal m i+1≤w) ∧
        ∀ a b, EqAt a b 1 1 (N.X i) → optimal m i≤a) ∧
    (∃ N : Net, N.Run RealGate m ∧ N.Has m ∧
      (∀ i≤m,N.X i=F (optimal m i)) ∧ N.Bound m (500000000008*(m+1)*2^m)) ∧
    (12≤m → ∃ N, Witness m (optimal m m+1) (optimal m m) (optimal m m) N) ∧
    ((start m-B m)*2^m+B m≤optimal m m) := by
  refine ⟨fun _ g ok i hi=>⟨peak g ok hi,fun _=>widths g ok hi,fun _ _=>dist g ok hi⟩,
    ?_,tight_upper,Provide.floor _ _⟩
  have h:=Tight.all_witness m
  exact ⟨_,h.run,h.has,fun _ _=>rfl,h.store⟩

theorem counts (m : Nat) :
    2*m+3+6*(4*m+15)+1+(2+2+2*3)*m=36*m+94 ∧
    (4*m+15)+m+2*m=7*m+15 := by omega

theorem separate (ht : a<4*m+15) (_hi : i<m) (hj : b<2*m) :
    C m a≠P i ∧ C m a≠T m b ∧ P i≠T m b := by
  refine ⟨fun e=>?_,fun e=>?_,fun e=>?_⟩
  · have := congrArg List.length (spaced_eq (cal_sp ht) (link_sp i) e)
    simp [cal,link] at this
  · have := congrArg List.length (spaced_eq (cal_sp ht) (ask_sp hj) e)
    simp [cal,ask] at this
  have := congrArg List.length (spaced_eq (link_sp i) (ask_sp hj) e)
  simp [link,ask] at this

theorem sample64 :
    optimal 64 64 = 311637228345912909530924661248 ∧
    optimal 64 63 = 155818614172956454765463164416 ∧
    36*64+94=2398 ∧ 7*64+15=463 := by
  decide +kernel

#print axioms three
#print axioms C_inj
#print axioms P_inj
#print axioms T_inj
#print axioms separate
#print axioms Fixed.Tri.target_bound
#print axioms height
#print axioms minimum_depth
#print axioms sample64
#print axioms counts
#print axioms tier0
#print axioms tier1
#print axioms tier2
end Fixed.Tri
