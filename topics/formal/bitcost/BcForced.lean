import BcFacts

namespace WordBits
set_option maxHeartbeats 1400000
variable {a i j k p:Nat} {x y z:Int}

theorem force_left (ha:4≤a) (hi:InBand a i) (hp:1≤p) (hx:InPool a x) (hy:InPool a y)
    (ne:M i≠x) (e:Relation p x y (M i)) : x=1 ∧ y=1 ∧ i=p := by
  rcases hx with rfl|⟨j,hj,rfl⟩ <;> rcases hy with rfl|⟨k,hk,rfl⟩
  · exact ⟨rfl,rfl,two_roots (by have:=hi.1;omega) e⟩
  · exact ((single_root hk.2.2 hi.2.2).1 e).elim
  · exact ((single_root hj.2.2 hi.2.2).2.1 e).elim
  exact (ne (congrArg M (all_large ha hp hj hk hi e).2.symm)).elim

theorem force_right (ha:4≤a) (hi:InBand a i) (hp:1≤p) (hx:InPool a x) (hy:InPool a y)
    (ne:M i≠x) (e:Relation p (M i) x y) : False := by
  rcases hx with rfl|⟨j,hj,rfl⟩ <;> rcases hy with rfl|⟨k,hk,rfl⟩
  · have lo:=large (show 2≤i by have:=hi.1;omega)
    have t:=Int.mul_le_mul_of_nonneg_right (up hp) (show 0≤M i by omega)
    unfold Relation at e;omega
  · exact (single_root hi.2.2 hk.2.2).2.1 e
  · exact (single_root hi.2.2 hj.2.2).2.2 e
  exact ne (congrArg M (all_large ha hp hi hj hk e).1)

theorem forced {c:Cell} (ha:4≤a) (hi:InBand a i) (hx:InPool a c.x) (hy:InPool a c.y)
    (ne:c.z≠c.x) (valid:c.ok) (out:c.z=M i) : c=direct i := by
  rcases c with ⟨x,y,p,r,op,z⟩
  simp only [Cell.ok] at valid
  change InPool a x at hx
  change InPool a y at hy
  change z≠x at ne
  change z=M i at out
  subst z
  rcases valid with ⟨⟨h,rfl⟩|⟨rfl,h⟩,_,_,e⟩
  · have rel:Relation p x y (M i):=by cases op <;> unfold Relation <;> simp only [Op.apply] at e <;> omega
    obtain ⟨rfl,rfl,rfl⟩:=force_left ha hi h hx hy ne rel
    have := up (show 4≤i by have:=hi.1;omega)
    cases op <;> first | rfl | (simp only [Op.apply,M] at e;omega)
  have rel:Relation r (M i) x y:=by cases op <;> unfold Relation <;> simp only [Op.apply] at e <;> omega
  exact (force_right ha hi h hx hy ne rel).elim

#print axioms forced
end WordBits
