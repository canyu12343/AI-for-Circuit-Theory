import AgExponentFamily
import AgExponentEven
import AgExponentTransfer

/-!
A03 pure-`Std` review entry combining:
- `AgExponentFamily`: algebraic identities & range bounds for the 4 witness families (`r ≥ 10`).
- `AgExponentEven`: equality-face bypass proof (`even_upper.md` + `even_upper.py`, kernel-checked
  all 128 subsets for `d ∈ {11, 13}`) and `14 ≤ w ≤ 21` arithmetic reductions (`edge_upper.md`).
- `AgExponentTransfer`: `M^4` finitization (`proof.md` §3.1), `3×3` determinant bound `480`
  (`det3_le_4_unit` + `affine_zero_of_large_root`), and dual-reference tail transfer
  `r = 10, 11 → r > 480` (`tail_right_shift_conditional`).

(The 208-module `URJoint` bridge lives separately in `AgExponentCore.lean`.)
-/

#print axioms Safe.Exp.odd_pos_family
#print axioms Safe.Exp.odd_neg_family
#print axioms Safe.Exp.even_pos_family
#print axioms Safe.Exp.even_neg_family
#print axioms Safe.Exp.Even.face_identities
#print axioms Safe.Exp.Even.bypass_triples
#print axioms Safe.Exp.Even.faceT_bounds
#print axioms Safe.Exp.Even.faceJ_big
#print axioms Safe.Exp.Even.pair_sets_buildable_11
#print axioms Safe.Exp.Even.pair_sets_buildable_13
#print axioms Safe.Exp.Even.initial_only_13
#print axioms Safe.Exp.Even.initial_only_11
#print axioms Safe.Exp.Even.Z_exact_11
#print axioms Safe.Exp.Even.Z_exact_13
#print axioms Safe.Exp.Even.all_128_closed_11
#print axioms Safe.Exp.Even.all_128_closed_13
#print axioms Safe.Exp.Even.edge_14_17_no_non_small_X
#print axioms Safe.Exp.Even.edge_18_21_only_two
#print axioms Safe.Exp.Even.small_X_margin
#print axioms Safe.Exp.Transfer.shift_ge_two_B
#print axioms Safe.Exp.Transfer.unique_small_rep
#print axioms Safe.Exp.Transfer.joint_aux_no_shift_after_diff
#print axioms Safe.Exp.Transfer.joint_aux_no_shift_ge_5M
#print axioms Safe.Exp.Transfer.at_most_one_shift
#print axioms Safe.Exp.Transfer.det3_le_4_unit
#print axioms Safe.Exp.Transfer.affine_zero_of_large_root
#print axioms Safe.Exp.Transfer.recover_shift_from_10_11
#print axioms Safe.Exp.Transfer.recover_aux_from_10_11
#print axioms Safe.Exp.Transfer.recover_H_from_10_11
#print axioms Safe.Exp.Transfer.tail_right_shift_conditional
