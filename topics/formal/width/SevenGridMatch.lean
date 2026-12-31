import SevenGridRows
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

namespace Evidence
variable (z:Frame w M J H a B C d b c η p r s u f h i q τ g)
include z


theorem realized (hh:h≤4) : Instance ((ticket w h i τ g q η).grid f)
    w M J H a B C d := by
  refine ⟨z.hw,z.base,z.mid,z.top,z.oj,eqA z,eqB z hh,eqC z hh,eqD z hh,?_,?_⟩
  · intro x y sx sy gate
    obtain ⟨t,xy|yx⟩:=z.coverage sx sy gate
    · obtain ⟨v,mem,eq⟩:=row_present z hh sx sy xy
      exact ⟨v,mem,.inl eq⟩
    obtain ⟨v,mem,eq⟩:=row_present z hh sy sx yx
    exact ⟨v,mem,.inr eq⟩
  intro v mem
  obtain ⟨t,mt,et⟩:=List.mem_map.mp (List.mem_filter.mp mem).1
  subst v
  have lim:=ts_iff.mp mt
  exact z.rowGate ⟨lim.1,lim.2,(l_eq z hh t).1,(z_eq z lim).2⟩

theorem accepted (hh:h≤4) :
    let k:=ticket w h i τ g q η
    k.grid f ∈ k.all := by
  intro k
  have hA:k.first.eval (X w)=a:=eqA z
  have hB:(k.second f).eval (X w)=B:=eqB z hh
  have hC:(k.third f).eval (X w)=C:=eqC z hh
  have hD:k.last.eval (X w)=d:=eqD z hh
  have top {v:Aff} {x:Int} (e:v.eval (X w)=x) (sm:Small M x) : ltBound v 256 :=
    lt_ok (lower z) (by rw [e,←scaled z];exact sm.2.1)
  have a0: k.aTest := by
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨top hA z.sa,gt_ok (lower z) ?_⟩,top hD z.sd⟩
    change 128*X w<D h i*k.first.slope*X w+D h i*k.first.bias
    rw [Int.mul_assoc,←Int.mul_add,←scaled_half z]
    change 2^(w-1)<D h i*k.first.eval (X w)
    rw [hA];exact z.above
  have bc:k.bcTest f := Bool.and_eq_true_iff.mpr ⟨top hB z.sb,top hC z.sc⟩
  simp only [Key.all,a0,↓reduceIte]
  exact List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨fs_mem z.oddF z.fAbs z.fNon,bc⟩,rfl⟩

#print axioms realized
#print axioms accepted
end Evidence
end Safe.Seven.Mesh
