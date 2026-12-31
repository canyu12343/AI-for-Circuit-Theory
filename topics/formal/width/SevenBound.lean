import SevenGridUniverse
import SevenGraphBound
import SevenPieces
import SevenK0000
import SevenK0021
import SevenK0022
import SevenK0023
import SevenK0024
import SevenK0076
import SevenK0077
import SevenK0080
import SevenK0082
import SevenK0083
import SevenK0124
import SevenK0125
import SevenK0128
import SevenK0134
import SevenK0136
import SevenK0138
import SevenK0139
import SevenK0140
import SevenK0188
import SevenK0189
import SevenK0190
import SevenK0191
import SevenK0192
import SevenK0193
import SevenK0194
import SevenK0195
import SevenK0196
import SevenK0197
import SevenK0198
import SevenK0204
import SevenK0209
import SevenK0210
import SevenK0211
import SevenK0212
import SevenK0213
import SevenK0214
import SevenK0215
import SevenK0216
import SevenK0217
import SevenK0218
import SevenK0219
import SevenK0220
import SevenK0284
import SevenK0317
import SevenK0322
import SevenK0372
import SevenK0389
import SevenK0419
import SevenK0460
import SevenK0471
import SevenK0488
import SevenK0494
import SevenK0497
import SevenK0503
import SevenK0567
import SevenK0579
import SevenK0604
import SevenK0643
import SevenK0650
import SevenK0655
import SevenK0658
import SevenK0661
import SevenK0666
import SevenK0669
import SevenK0733
import SevenK0797
import SevenK0829
import SevenK0839
import SevenK0849
import SevenK0873
import SevenK0875
import SevenK0879
import SevenK0881
import SevenK0883
import SevenK0887
import SevenK0951
import SevenK0983
import SevenK1009
import SevenK1012
import SevenK1022
import SevenK1041
import SevenK1043
import SevenK1045
import SevenK1047
import SevenK1049
import SevenK1051
import SevenK1053
import SevenK1055
import SevenK1119
import SevenK1183
import SevenK1207
import SevenK1211
import SevenK1213
import SevenK1218
import SevenK1276
import SevenK1279
import SevenK1283
import SevenK1285
import SevenK1289
import SevenK1291
import SevenK1292
import SevenK1293
import SevenK1296
import SevenK1299
import SevenK1301
import SevenK1306
import SevenK1307

namespace Safe.Seven
theorem kernel_table : Check.Accepted Mesh.count Mesh.grids :=
  Check.checked (Check.append (Check.append (Check.append (Check.append (Check.append (Check.append Kernel.segment_0 (Check.append Kernel.segment_21 Kernel.segment_22)) (Check.append Kernel.segment_23 (Check.append Kernel.segment_24 Kernel.segment_76))) (Check.append (Check.append Kernel.segment_77 (Check.append Kernel.segment_80 Kernel.segment_82)) (Check.append (Check.append Kernel.segment_83 Kernel.segment_124) (Check.append Kernel.segment_125 Kernel.segment_128)))) (Check.append (Check.append (Check.append Kernel.segment_134 (Check.append Kernel.segment_136 Kernel.segment_138)) (Check.append Kernel.segment_139 (Check.append Kernel.segment_140 Kernel.segment_188))) (Check.append (Check.append Kernel.segment_189 (Check.append Kernel.segment_190 Kernel.segment_191)) (Check.append (Check.append Kernel.segment_192 Kernel.segment_193) (Check.append Kernel.segment_194 Kernel.segment_195))))) (Check.append (Check.append (Check.append (Check.append Kernel.segment_196 (Check.append Kernel.segment_197 Kernel.segment_198)) (Check.append Kernel.segment_204 (Check.append Kernel.segment_209 Kernel.segment_210))) (Check.append (Check.append Kernel.segment_211 (Check.append Kernel.segment_212 Kernel.segment_213)) (Check.append (Check.append Kernel.segment_214 Kernel.segment_215) (Check.append Kernel.segment_216 Kernel.segment_217)))) (Check.append (Check.append (Check.append Kernel.segment_218 (Check.append Kernel.segment_219 Kernel.segment_220)) (Check.append (Check.append Kernel.segment_284 Kernel.segment_317) (Check.append Kernel.segment_322 Kernel.segment_372))) (Check.append (Check.append Kernel.segment_389 (Check.append Kernel.segment_419 Kernel.segment_460)) (Check.append (Check.append Kernel.segment_471 Kernel.segment_488) (Check.append Kernel.segment_494 Kernel.segment_497)))))) (Check.append (Check.append (Check.append (Check.append (Check.append Kernel.segment_503 (Check.append Kernel.segment_567 Kernel.segment_579)) (Check.append Kernel.segment_604 (Check.append Kernel.segment_643 Kernel.segment_650))) (Check.append (Check.append Kernel.segment_655 (Check.append Kernel.segment_658 Kernel.segment_661)) (Check.append (Check.append Kernel.segment_666 Kernel.segment_669) (Check.append Kernel.segment_733 Kernel.segment_797)))) (Check.append (Check.append (Check.append Kernel.segment_829 (Check.append Kernel.segment_839 Kernel.segment_849)) (Check.append (Check.append Kernel.segment_873 Kernel.segment_875) (Check.append Kernel.segment_879 Kernel.segment_881))) (Check.append (Check.append Kernel.segment_883 (Check.append Kernel.segment_887 Kernel.segment_951)) (Check.append (Check.append Kernel.segment_983 Kernel.segment_1009) (Check.append Kernel.segment_1012 Kernel.segment_1022))))) (Check.append (Check.append (Check.append (Check.append Kernel.segment_1041 (Check.append Kernel.segment_1043 Kernel.segment_1045)) (Check.append Kernel.segment_1047 (Check.append Kernel.segment_1049 Kernel.segment_1051))) (Check.append (Check.append Kernel.segment_1053 (Check.append Kernel.segment_1055 Kernel.segment_1119)) (Check.append (Check.append Kernel.segment_1183 Kernel.segment_1207) (Check.append Kernel.segment_1211 Kernel.segment_1213)))) (Check.append (Check.append (Check.append Kernel.segment_1218 (Check.append Kernel.segment_1276 Kernel.segment_1279)) (Check.append (Check.append Kernel.segment_1283 Kernel.segment_1285) (Check.append Kernel.segment_1289 Kernel.segment_1291))) (Check.append (Check.append Kernel.segment_1292 (Check.append Kernel.segment_1293 Kernel.segment_1296)) (Check.append (Check.append Kernel.segment_1299 Kernel.segment_1301) (Check.append Kernel.segment_1306 Kernel.segment_1307)))))))

theorem classification : Classification :=
  Check.reduce Mesh.count Mesh.grids Mesh.covers kernel_table

#print axioms kernel_table
#print axioms classification
end Safe.Seven

namespace Safe.Seven
open Gap

/-- Cutting normalized odd fundamentals to 3w−7 bits preserves each
budget n≤|T|+2. Values may be repeated in a witness program. -/
theorem bound (w n : Nat) (T : List Int) (hw : 9≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T) (budget : n≤T.length+2) :
    (∃ l, Circuit l ∧ Outputs T l ∧ Fits (3*w-7) l ∧ l.length≤n) ↔
      ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n :=
  Graph.bound w n T hw nd no1 fit budget classification

/-- Exponent caps cover both input shifts and exact output shifts. -/
theorem bound_shift (w n : Nat) (T : List Int) (hw : 9≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T) (budget : n≤T.length+2) :
    FeasibleWith T (3*w-7) (3*w-7) (·≤3*w-7) n ↔
      ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n :=
  Graph.bound_shift w n T hw nd no1 fit budget classification

/-- A circuit within the two-extra budget implies the existence of an
optimum inside both caps. The minimum ranges over unrestricted circuits. -/
theorem optimum (w : Nat) (T : List Int) (hw : 9≤w) (nd : T.Nodup)
    (no1 : 1∉T) (fit : Fits w T)
    (incumbent : ∃ l, Circuit l ∧ Outputs T l ∧ l.length≤T.length+2) :
    ∃ l, Capped (3*w-7) (·≤3*w-7) l ∧ Outputs T l ∧ Fits (3*w-7) l ∧
      ∀ m, Circuit m → Outputs T m → l.length≤m.length := by
  suffices h : ∀ n, n≤T.length+2 → (∃ l, Circuit l ∧ Outputs T l ∧ l.length≤n) →
      ∃ l, Capped (3*w-7) (·≤3*w-7) l ∧ Outputs T l ∧ Fits (3*w-7) l ∧
        ∀ m, Circuit m → Outputs T m → l.length≤m.length from
    h (T.length+2) (Nat.le_refl _) incumbent
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro le witness
    by_cases shorter : ∃ m, Circuit m ∧ Outputs T m ∧ m.length<n
    · obtain ⟨m,c,o,lm⟩ := shorter
      exact ih m.length lm (by omega) ⟨m,c,o,Nat.le_refl _⟩
    obtain ⟨l,c,o,b,ll⟩ := (bound_shift w n T hw nd no1 fit le).mpr witness
    refine ⟨l,c,o,b,?_⟩
    intro m cm om
    have ge : ¬m.length<n := fun lt => shorter ⟨m,cm,om,lt⟩
    omega

#print axioms bound
#print axioms bound_shift
#print axioms optimum
end Safe.Seven
