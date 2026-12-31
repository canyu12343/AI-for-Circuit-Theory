import SevenGridDecode
import SevenGridMatch

namespace Safe.Seven.Mesh

/-- Every narrow instance reaches a specific affine grid. In particular,
    all rows are actual gates for J and no possible anchor pair is lost. -/
theorem covers : Universe count grids := by
  intro w p r s u h i τ M J H a B C d b c η f g q z hh
  obtain ⟨_,jlo,jhi⟩:=Evidence.short_j z
  obtain ⟨idx,lt,eq⟩:=lookup z.hlo hh z.hi z.gt (z.gBound hh) z.og z.qAbs z.oddQ z.sign jlo jhi
  refine ⟨idx,lt,(ticket w h i τ g q η).grid f,?_,Evidence.realized z hh⟩
  rw [grids,eq]
  exact Evidence.accepted z hh

#print axioms covers
end Safe.Seven.Mesh
