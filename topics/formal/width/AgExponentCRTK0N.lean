import AgExponentCRTData

namespace Safe.Exp.CRT

theorem periods_k0_neg_valid : allModuliAndResidues p_k0_neg = true := by decide
theorem periods_k0_neg_nodup : allNodupRows p_k0_neg = true := by decide
private theorem c0 : checkCRT p_k0_neg 0 13 32 = true := by decide
private theorem c1 : checkCRT p_k0_neg 0 33 52 = true := by decide
private theorem c2 : checkCRT p_k0_neg 0 53 72 = true := by decide
private theorem c3 : checkCRT p_k0_neg 0 73 92 = true := by decide
private theorem c4 : checkCRT p_k0_neg 0 93 112 = true := by decide
private theorem c5 : checkCRT p_k0_neg 0 113 132 = true := by decide
private theorem c6 : checkCRT p_k0_neg 0 133 152 = true := by decide
private theorem c7 : checkCRT p_k0_neg 0 153 172 = true := by decide
private theorem c8 : checkCRT p_k0_neg 0 173 192 = true := by decide
private theorem c9 : checkCRT p_k0_neg 0 193 212 = true := by decide
private theorem c10 : checkCRT p_k0_neg 0 213 232 = true := by decide
private theorem c11 : checkCRT p_k0_neg 0 233 252 = true := by decide
private theorem c12 : checkCRT p_k0_neg 0 253 272 = true := by decide
private theorem c13 : checkCRT p_k0_neg 0 273 292 = true := by decide
private theorem c14 : checkCRT p_k0_neg 0 293 312 = true := by decide
private theorem c15 : checkCRT p_k0_neg 0 313 332 = true := by decide
private theorem c16 : checkCRT p_k0_neg 0 333 352 = true := by decide
private theorem c17 : checkCRT p_k0_neg 0 353 372 = true := by decide
private theorem c18 : checkCRT p_k0_neg 0 373 392 = true := by decide
private theorem c19 : checkCRT p_k0_neg 0 393 412 = true := by decide
private theorem c20 : checkCRT p_k0_neg 0 413 432 = true := by decide
private theorem c21 : checkCRT p_k0_neg 0 433 452 = true := by decide
private theorem c22 : checkCRT p_k0_neg 0 453 472 = true := by decide
private theorem c23 : checkCRT p_k0_neg 0 473 480 = true := by decide
theorem periods_k0_neg_crt : checkCRT p_k0_neg 0 13 480 = true := checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15) c16) c17) c18) c19) c20) c21) c22) c23
end Safe.Exp.CRT
