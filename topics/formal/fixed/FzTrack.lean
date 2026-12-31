import FixedBounds

namespace Fixed.Ratios

/-- An unshifted parent on at least one incoming edge. No sign
    restriction. The divisor may still be any power of two. -/
def Plain (x y z : Int) : Prop :=
  ∃ a b r : Shift, (a.n=0 ∨ b.n=0) ∧ a.weight*x+b.weight*y=r.weight*z

/-- One term of this expansion has exponent at most zero after
    restoring the common denominator. -/
def Track (v : Int) (n : Nat) : Prop :=
  ∃ (l : List Term) (f : Nat), Proper 0 l ∧ score 0 l = 2^f*v ∧ l.length ≤ n ∧ ∃ t ∈ l, t.exp ≤ (f:Int)

namespace Track
variable {x y z : Int} {m n : Nat}

theorem one : Track 1 1 :=
  ⟨[⟨true,0⟩],0,by simp [Proper],rfl,Nat.le_refl _,⟨true,0⟩,by simp,Int.le_refl _⟩

theorem gate (g : Plain x y z) (bx : Track x m) (by' : Track y n) :
    Track z (m+n) := by
  obtain ⟨a,b,r,low,h⟩ := g
  obtain ⟨l,p,pl,el,sl,t,ht,lt⟩ := bx
  obtain ⟨s,q,ps,es,ss,u',hu,lu⟩ := by'
  let e := p+q
  obtain ⟨u,eu⟩ := shift_scaled (d:=q+a.n) (m:=e) (e:=a.n)
    (h:=0) (j:=(q:Int)+a.n) a.sign pl el (by omega) (by unfold e;omega)
  obtain ⟨v,ev⟩ := shift_scaled (d:=p+b.n) (m:=e) (e:=b.n)
    (h:=0) (j:=(p:Int)+b.n) b.sign ps es (by omega) (by unfold e;omega)
  let w := l.map (shiftTerm a.sign ((q:Int)+a.n)) ++ s.map (shiftTerm b.sign ((p:Int)+b.n))
  have pw : Proper 0 w := proper_append.mpr ⟨u,v⟩
  have sw : score 0 w = 2^e*(r.weight*z) := by
    rw [←h,Budget.act a,Budget.act b,Int.mul_add,←eu,←ev]
    exact score_append
  obtain ⟨p1,e1⟩ := shift_repr (j:=0) (h:=0) (d:=0) r.sign pw rfl
  refine ⟨_,e+r.n,p1,?_,?_,?_⟩
  · rw [e1,sw,Int.pow_add 2 e r.n]
    by_cases hs : r.sign=true <;> simp [times,Shift.weight,hs,Int.mul_neg,Int.neg_mul,Int.mul_assoc]
  · simp only [w,List.length_map,List.length_append];omega
  · suffices ∃ t ∈ w, t.exp ≤ ((e+r.n:Nat):Int) by
      obtain ⟨t,m,j⟩ := this
      refine ⟨_,List.mem_map_of_mem m,?_⟩
      simp only [shiftTerm];omega
    unfold w
    rcases low with e1|e2
    · exact ⟨_,List.mem_append.mpr (.inl (List.mem_map_of_mem ht)),by
        simp only [shiftTerm];unfold e;omega⟩
    · exact ⟨_,List.mem_append.mpr (.inr (List.mem_map_of_mem hu)),by
        simp only [shiftTerm];unfold e;omega⟩

theorem negative (b : Track x m) : Track (-x) m := by
  obtain ⟨l,p,pl,s,k,t,mt,lt⟩ := b
  obtain ⟨q,eq⟩ := shift_repr (j:=0) (h:=0) (d:=0) false pl rfl
  exact ⟨_,p,q,by rw [eq,s];simp [times,Int.mul_neg],by simpa using k,_,List.mem_map_of_mem mt,by simp [shiftTerm,lt]⟩

end Track
end Fixed.Ratios
