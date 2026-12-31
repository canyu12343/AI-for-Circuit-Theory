import FtTrace

namespace Fixed.Ratios.ArrayData
open Four

variable {B : Book} {S : Addresses} {d : List Int} {m : Nat} (L : ArrayData B d m)

theorem recover (ok : B.WithD S d) :
    ∃ c : Chain B d m, Decode B (c.x m) (L.X m) := by
  obtain ⟨x,x0,step,hx⟩ := L.traceX
  obtain ⟨y,hy⟩ := L.traceY
  obtain ⟨z,hz⟩ := L.traceZ
  refine ⟨⟨L.a,L.b,L.c,L.ab,L.ac,L.bc,L.u,L.v,L.w,L.inventory,
    x,y,z,x0,step,L.distinct,?_,?_,?_⟩,hx _ (Nat.le_refl _)⟩
  · intro i hi
    obtain ⟨_,h,q⟩ := L.first i hi
    exact h.identity ok.positive (hx i (by omega)) (hy i hi) L.pairW L.marker q
  · intro i hi
    obtain ⟨_,h,q⟩ := L.second i hi
    have a : Decode B (if i%2 = 0 then L.u else L.v) (if i%2 = 0 then L.U else L.V) := by
      split
      · exact L.pairU
      · exact L.pairV
    exact h.identity ok.positive (hy i hi) (hz i hi) a L.marker q
  · intro i hi
    obtain ⟨_,h,q⟩ := L.third i hi
    exact h.identity ok.positive (hx i (by omega)) (hz i hi) (hx _ hi) L.marker q

/-- The forced lower bound on the last stored integer. Neither a word limit
    on the other gates nor an assumed normal form for them is used. -/
theorem large {cap w : Nat} (ok : B.WithD S d) (small : Small B cap)
    (hm : 2 ≤ m) (endValue : (L.X m).natAbs < 2^w) :
    2^m ≤ 3*(max w cap+cap)+4 := by
  obtain ⟨c,hc⟩ := L.recover ok
  exact c.word ok hm (Decode.encodes hc small) endValue

#print axioms large
end Fixed.Ratios.ArrayData
