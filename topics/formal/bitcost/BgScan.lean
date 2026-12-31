import BgEnough
import BgCatalog

namespace LP
set_option maxHeartbeats 18000000
set_option maxRecDepth 6800

def full := lookup [] catalog

def scan (S:List Nat) (h:Nat) :=
  !full.testBit h || S.contains h || (lookup S catalog).testBit h ||
    decide (20+4*(h::S).length≤charge (h::S)+residual (h::S))

def pairRow (i:Nat) := oddList.all (scan [i])
def tripleRow (i:Nat) := low.all fun j=>i==j || low.all (scan [i,j])

theorem row0 : oddList.all (fun h=>decide (Optional h) |> fun ok=> !ok || full.testBit h)=true:=by
  decide +kernel

private theorem pair3 : pairRow 3=true:=by decide +kernel
private theorem triple3 : tripleRow 3=true:=by decide +kernel

private theorem pair9 : pairRow 9=true:=by decide +kernel
private theorem triple9 : tripleRow 9=true:=by decide +kernel

private theorem pair11 : pairRow 11=true:=by decide +kernel
private theorem triple11 : tripleRow 11=true:=by decide +kernel

private theorem pair15 : pairRow 15=true:=by decide +kernel
private theorem triple15 : tripleRow 15=true:=by decide +kernel

private theorem pair29 : pairRow 29=true:=by decide +kernel
private theorem triple29 : tripleRow 29=true:=by decide +kernel

private theorem pair37 : pairRow 37=true:=by decide +kernel
private theorem triple37 : tripleRow 37=true:=by decide +kernel

private theorem pair39 : pairRow 39=true:=by decide +kernel
private theorem triple39 : tripleRow 39=true:=by decide +kernel

private theorem pair49 : pairRow 49=true:=by decide +kernel
private theorem triple49 : tripleRow 49=true:=by decide +kernel

private theorem pair71 : pairRow 71=true:=by decide +kernel
private theorem triple71 : tripleRow 71=true:=by decide +kernel

private theorem pair73 : pairRow 73=true:=by decide +kernel
private theorem triple73 : tripleRow 73=true:=by decide +kernel

private theorem pair75 : pairRow 75=true:=by decide +kernel
private theorem triple75 : tripleRow 75=true:=by decide +kernel

private theorem pair77 : pairRow 77=true:=by decide +kernel
private theorem triple77 : tripleRow 77=true:=by decide +kernel

private theorem pair173 : pairRow 173=true:=by decide +kernel
private theorem triple173 : tripleRow 173=true:=by decide +kernel

private theorem pair257 : pairRow 257=true:=by decide +kernel
private theorem triple257 : tripleRow 257=true:=by decide +kernel

private theorem pair513 : pairRow 513=true:=by decide +kernel
private theorem triple513 : tripleRow 513=true:=by decide +kernel

private theorem pair1025 : pairRow 1025=true:=by decide +kernel
private theorem triple1025 : tripleRow 1025=true:=by decide +kernel

private theorem pair1027 : pairRow 1027=true:=by decide +kernel
private theorem triple1027 : tripleRow 1027=true:=by decide +kernel

theorem every_row : ∀i∈low,pairRow i=true ∧ tripleRow i=true:=by
  intro i m
  simp only [low,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|m
  · exact ⟨pair3,triple3⟩
  rcases m with rfl|m
  · exact ⟨pair9,triple9⟩
  rcases m with rfl|m
  · exact ⟨pair11,triple11⟩
  rcases m with rfl|m
  · exact ⟨pair15,triple15⟩
  rcases m with rfl|m
  · exact ⟨pair29,triple29⟩
  rcases m with rfl|m
  · exact ⟨pair37,triple37⟩
  rcases m with rfl|m
  · exact ⟨pair39,triple39⟩
  rcases m with rfl|m
  · exact ⟨pair49,triple49⟩
  rcases m with rfl|m
  · exact ⟨pair71,triple71⟩
  rcases m with rfl|m
  · exact ⟨pair73,triple73⟩
  rcases m with rfl|m
  · exact ⟨pair75,triple75⟩
  rcases m with rfl|m
  · exact ⟨pair77,triple77⟩
  rcases m with rfl|m
  · exact ⟨pair173,triple173⟩
  rcases m with rfl|m
  · exact ⟨pair257,triple257⟩
  rcases m with rfl|m
  · exact ⟨pair513,triple513⟩
  rcases m with rfl|m
  · exact ⟨pair1025,triple1025⟩
  subst i;exact ⟨pair1027,triple1027⟩

#print axioms every_row
end LP
