import BgConstants
namespace LP
set_option maxHeartbeats 18000000
set_option maxRecDepth 7000

def band (i:Nat) := ((List.range 128).map (fun j=>256*i+2*j+1)).all checkWeight

private theorem band0 : band 0=true:=by decide +kernel

private theorem band1 : band 1=true:=by decide +kernel

private theorem band2 : band 2=true:=by decide +kernel

private theorem band3 : band 3=true:=by decide +kernel

private theorem band4 : band 4=true:=by decide +kernel

private theorem band5 : band 5=true:=by decide +kernel

private theorem band6 : band 6=true:=by decide +kernel

private theorem band7 : band 7=true:=by decide +kernel

theorem helper_rows {h:Nat} (q:Tag h) : checkWeight h=true:=by
  have v:∀i:Nat,i<8→band i=true:=by
    intro i w
    have m:i∈[0,1,2,3,4,5,6,7]:=List.mem_range.mpr w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|m
    · exact band0
    rcases m with rfl|m
    · exact band1
    rcases m with rfl|m
    · exact band2
    rcases m with rfl|m
    · exact band3
    rcases m with rfl|m
    · exact band4
    rcases m with rfl|m
    · exact band5
    rcases m with rfl|m
    · exact band6
    subst i;exact band7
  unfold Tag at q
  have d:=v (h/256) (by omega)
  rw [band,List.all_eq_true] at d
  exact d h (List.mem_map.mpr ⟨h%256/2,List.mem_range.mpr (by omega),by omega⟩)

end LP
