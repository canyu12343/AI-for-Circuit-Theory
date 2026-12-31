import FsDualCases

/- The actual even quartic control returned by the unmodified negative
   search engine with one extra gate. Every numeral is a residue in
   the same finite ring, including intermediate labels. -/
namespace FiniteShift.Transpose
open Order122
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

def exampleBank : Labels := [0,1,8203,8207,8191]
def exampleTarget : Value := 9001151604744555
def exampleJob : Job := .step 0 0 (.step 0 1 (.step 1 2 (.step 2 3 (.endpoint []))))

/-- Recovered original forward computation, replayed in reverse order. -/
theorem positive_back : Back exampleBank 5 [exampleTarget] := by
  rw [Back]
  refine ⟨9005514741796875,768609973267512331,0,0,by decide,?_⟩
  change Back exampleBank 4 [9005514741796875,768609973267512331]
  rw [Back]
  refine ⟨69810191796875,69810191796875,0,7,by decide,?_⟩
  change Back exampleBank 3 [69810191796875,69810191796875,768609973267512331]
  rw [Back]
  refine ⟨768609973267512331,768609973300800171,65,100,by decide,?_⟩
  change Back exampleBank 2 [768609973267512331,768609973300800171,768609973267512331]
  rw [Back]
  refine ⟨768609973300800171,768609973300800171,105,0,by decide,?_⟩
  change Back exampleBank 1 [768609973300800171,768609973300800171,768609973300800171]
  rw [Back]
  refine ⟨8203,8191,22,90,by decide,?_⟩
  change Back exampleBank 0 [8203,8191]
  rw [Back]
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · decide
  rw [List.mem_singleton] at m
  rw [m]
  decide

theorem positive_scan : Scan exampleBank exampleTarget 4 [1] :=
  direct List.mem_cons_self positive_back

/-- The specific scheduled hit found at assignment 13,679,107. -/
theorem positive_job : Hits exampleBank exampleTarget exampleJob [1] := by
  rw [exampleJob,Hits]
  refine ⟨7,?_⟩
  change Hits exampleBank exampleTarget (.step 0 1 (.step 1 2 (.step 2 3 (.endpoint []))))
    [129,1]
  rw [Hits]
  refine ⟨65,?_⟩
  change Hits exampleBank exampleTarget (.step 1 2 (.step 2 3 (.endpoint [])))
    [768614336404562588,129,1]
  rw [Hits]
  refine ⟨5,?_⟩
  change Hits exampleBank exampleTarget (.step 2 3 (.endpoint []))
    [768614336404498764,768614336404562588,129,1]
  rw [Hits]
  refine ⟨100,?_⟩
  change Endpoint exampleBank
    [36221761309636593,768614336404498764,768614336404562588,129,1] [] exampleTarget
  refine ⟨768609973300800171,0,?_,?_,by decide⟩
  · change PairSum exampleBank 768609973300800171
    exact ⟨34405875712,768609938894924459,
      ⟨8203,by decide,22,by decide⟩,⟨8191,by decide,90,by decide⟩,by decide⟩
  change (0:Value)=0
  rfl

#print axioms positive_back
#print axioms positive_scan
#print axioms positive_job
end FiniteShift.Transpose
