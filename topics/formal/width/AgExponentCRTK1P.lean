import AgExponentCRTData

namespace Safe.Exp.CRT

theorem periods_k1_pos_valid : allModuliAndResidues p_k1_pos = true := by decide
theorem periods_k1_pos_nodup : allNodupRows p_k1_pos = true := by decide
private theorem c0 : checkCRT p_k1_pos 1 13 32 = true := by decide
private theorem c1 : checkCRT p_k1_pos 1 33 52 = true := by decide
private theorem c2 : checkCRT p_k1_pos 1 53 72 = true := by decide
private theorem c3 : checkCRT p_k1_pos 1 73 92 = true := by decide
private theorem c4 : checkCRT p_k1_pos 1 93 112 = true := by decide
private theorem c5 : checkCRT p_k1_pos 1 113 132 = true := by decide
private theorem c6 : checkCRT p_k1_pos 1 133 152 = true := by decide
private theorem c7 : checkCRT p_k1_pos 1 153 172 = true := by decide
private theorem c8 : checkCRT p_k1_pos 1 173 192 = true := by decide
private theorem c9 : checkCRT p_k1_pos 1 193 212 = true := by decide
private theorem c10 : checkCRT p_k1_pos 1 213 232 = true := by decide
private theorem c11 : checkCRT p_k1_pos 1 233 252 = true := by decide
private theorem c12 : checkCRT p_k1_pos 1 253 272 = true := by decide
private theorem c13 : checkCRT p_k1_pos 1 273 292 = true := by decide
private theorem c14 : checkCRT p_k1_pos 1 293 312 = true := by decide
private theorem c15 : checkCRT p_k1_pos 1 313 332 = true := by decide
private theorem c16 : checkCRT p_k1_pos 1 333 352 = true := by decide
private theorem c17 : checkCRT p_k1_pos 1 353 372 = true := by decide
private theorem c18 : checkCRT p_k1_pos 1 373 392 = true := by decide
private theorem c19 : checkCRT p_k1_pos 1 393 412 = true := by decide
private theorem c20 : checkCRT p_k1_pos 1 413 432 = true := by decide
private theorem c21 : checkCRT p_k1_pos 1 433 452 = true := by decide
private theorem c22 : checkCRT p_k1_pos 1 453 472 = true := by decide
private theorem c23 : checkCRT p_k1_pos 1 473 480 = true := by decide
theorem periods_k1_pos_crt : checkCRT p_k1_pos 1 13 480 = true := checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (checkCRT_split (by omega) (by omega) (c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15) c16) c17) c18) c19) c20) c21) c22) c23
end Safe.Exp.CRT
