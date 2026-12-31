import AgExponentCRTK0P
import AgExponentCRTK0N
import AgExponentCRTK1P
import AgExponentCRTK1N

namespace Safe.Exp.CRT

theorem period_primes_valid : periodPrimes.all isPrime = true := by decide
theorem periods_total_rows :
    countRows p_k0_pos + countRows p_k0_neg + countRows p_k1_pos + countRows p_k1_neg = 1013 := by decide
theorem edge_total_rows :
    countRows e_k0_pos + countRows e_k0_neg + countRows e_k1_pos + countRows e_k1_neg = 40 := by decide
theorem edge_k0_pos_crt : checkCRT e_k0_pos 0 7 12 = true := by decide
theorem edge_k0_neg_crt : checkCRT e_k0_neg 0 7 12 = true := by decide
theorem edge_k1_pos_crt : checkCRT e_k1_pos 1 7 12 = true := by decide
theorem edge_k1_neg_crt : checkCRT e_k1_neg 1 7 12 = true := by decide
theorem edge_valid_k0_pos : allModuliAndResidues e_k0_pos = true := by decide
theorem edge_valid_k0_neg : allModuliAndResidues e_k0_neg = true := by decide
theorem edge_valid_k1_pos : allModuliAndResidues e_k1_pos = true := by decide
theorem edge_valid_k1_neg : allModuliAndResidues e_k1_neg = true := by decide
theorem edge_nodup_k0_pos : allNodupRows e_k0_pos = true := by decide
theorem edge_nodup_k0_neg : allNodupRows e_k0_neg = true := by decide
theorem edge_nodup_k1_pos : allNodupRows e_k1_pos = true := by decide
theorem edge_nodup_k1_neg : allNodupRows e_k1_neg = true := by decide

end Safe.Exp.CRT

#print axioms Safe.Exp.CRT.period_primes_valid
#print axioms Safe.Exp.CRT.periods_total_rows
#print axioms Safe.Exp.CRT.edge_total_rows
#print axioms Safe.Exp.CRT.periods_k0_pos_crt
#print axioms Safe.Exp.CRT.periods_k0_neg_crt
#print axioms Safe.Exp.CRT.periods_k1_pos_crt
#print axioms Safe.Exp.CRT.periods_k1_neg_crt
#print axioms Safe.Exp.CRT.periods_k0_pos_valid
#print axioms Safe.Exp.CRT.periods_k0_neg_valid
#print axioms Safe.Exp.CRT.periods_k1_pos_valid
#print axioms Safe.Exp.CRT.periods_k1_neg_valid
#print axioms Safe.Exp.CRT.periods_k0_pos_nodup
#print axioms Safe.Exp.CRT.periods_k0_neg_nodup
#print axioms Safe.Exp.CRT.periods_k1_pos_nodup
#print axioms Safe.Exp.CRT.periods_k1_neg_nodup
#print axioms Safe.Exp.CRT.edge_k0_pos_crt
#print axioms Safe.Exp.CRT.edge_k0_neg_crt
#print axioms Safe.Exp.CRT.edge_k1_pos_crt
#print axioms Safe.Exp.CRT.edge_k1_neg_crt
#print axioms Safe.Exp.CRT.edge_valid_k0_pos
#print axioms Safe.Exp.CRT.edge_valid_k0_neg
#print axioms Safe.Exp.CRT.edge_valid_k1_pos
#print axioms Safe.Exp.CRT.edge_valid_k1_neg
#print axioms Safe.Exp.CRT.edge_nodup_k0_pos
#print axioms Safe.Exp.CRT.edge_nodup_k0_neg
#print axioms Safe.Exp.CRT.edge_nodup_k1_pos
#print axioms Safe.Exp.CRT.edge_nodup_k1_neg
