import GpTightBound

namespace Fixed.Tri

/-- Joint witness with the observed final primitive, all physical gates,
    actual unassigned coverage, stored labels and both shift distances. -/
structure Witness (m w l r : Nat) (N : Net) : Prop where
  finalX : N.X m=F (optimal m m)
  run : N.Run Build.RealGate m
  has : N.Has m
  store : N.Bound m w
  shifts : N.Run (ShiftBox l r) m

namespace Tight
open Provide

theorem witness {m w l r : Nat} {sel : Nat → Bool}
    (large : linear m+8≤w) (size : optimal m m<w) (hw : Storage m sel w)
    (initial : linear m≤l) (cap : optimal m m≤l) (hr : Demand m sel r) :
    Witness m w l r (network sel m) :=
  ⟨rfl,run _ _,has _ _,bound large size hw,run_box initial cap hr⟩

theorem no_old (m w : Nat) : Storage m (fun _ => true) w := by
  intro j hj h
  contradiction

theorem sharp {m : Nat} (hm : 12≤m) :
    Witness m (optimal m m+1) (optimal m m) (optimal m m) (network (fun _ => true) m) := by
  have t := shift_room hm
  exact witness (by omega) (by omega) (no_old _ _) (by omega) (by omega) (full _ _)

theorem all_room (m : Nat) : linear m+8≤500000000008*(m+1)*2^m ∧
    optimal m m<500000000008*(m+1)*2^m := by
  have t := start_le m
  have p := top m m
  have f := Nat.le_mul_of_pos_right (500000000008*(m+1)) (Nat.two_pow_pos m)
  unfold linear at *
  refine ⟨by omega, Nat.lt_of_le_of_lt p ?_⟩
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos m)

theorem all_witness (m : Nat) :
    let w := 500000000008*(m+1)*2^m
    Witness m w w w (network (fun _ => true) m) := by
  obtain ⟨a,b⟩ := all_room m
  dsimp only
  apply witness a b (no_old _ _) (by omega) (by omega)
  intro j hj _
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (u_top hj) (Nat.le_of_lt b))

end Tight

theorem physical_upper : ∃ K : Nat, ∀ m : Nat, ∃ N : Net,
    N.Run Build.RealGate m ∧ N.Has m ∧ N.Bound m (K*(m+1)*2^m) ∧
    N.X m=F (optimal m m) := by
  refine ⟨500000000008,fun m => ?_⟩
  have h := Tight.all_witness m
  exact ⟨_,h.run,h.has,h.store,h.finalX⟩

theorem tight_upper {m : Nat} (hm : 12≤m) :
    ∃ N, Witness m (optimal m m+1) (optimal m m) (optimal m m) N :=
  ⟨_,Tight.sharp hm⟩

#print axioms Tight.witness
#print axioms tight_upper
#print axioms physical_upper
end Fixed.Tri
