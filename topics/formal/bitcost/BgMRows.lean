import BgConstants
namespace LP
set_option maxHeartbeats 18000000
set_option maxRecDepth 7000

private theorem checks7 : oddList.all (checkMargin 7)=true:=by decide +kernel

private theorem checks19 : oddList.all (checkMargin 19)=true:=by decide +kernel

private theorem checks27 : oddList.all (checkMargin 27)=true:=by decide +kernel

private theorem checks41 : oddList.all (checkMargin 41)=true:=by decide +kernel

private theorem checks61 : oddList.all (checkMargin 61)=true:=by decide +kernel

private theorem checks113 : oddList.all (checkMargin 113)=true:=by decide +kernel

private theorem checks137 : oddList.all (checkMargin 137)=true:=by decide +kernel

private theorem checks331 : oddList.all (checkMargin 331)=true:=by decide +kernel

private theorem checks1097 : oddList.all (checkMargin 1097)=true:=by decide +kernel

theorem margin_rows : ∀z∈marginal,oddList.all (checkMargin z)=true:=by
  intro z m
  simp only [marginal,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|m
  · exact checks7
  rcases m with rfl|m
  · exact checks19
  rcases m with rfl|m
  · exact checks27
  rcases m with rfl|m
  · exact checks41
  rcases m with rfl|m
  · exact checks61
  rcases m with rfl|m
  · exact checks113
  rcases m with rfl|m
  · exact checks137
  rcases m with rfl|m
  · exact checks331
  subst z;exact checks1097

end LP
