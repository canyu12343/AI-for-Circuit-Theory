import FtCore
import FaDigits
import FaAction

namespace Fixed.Ratios

/-- A signed two-power expansion with an arbitrary common denominator. -/
def Budget (v : Int) (n : Nat) : Prop :=
  ∃ (l : List Term) (f : Nat), Proper 0 l ∧ score 0 l = 2^f*v ∧ l.length ≤ n

namespace Budget
variable {x y z : Int} {m n : Nat}

theorem one : Budget 1 1 :=
  ⟨[⟨true,0⟩],0,by simp [Proper],rfl,Nat.le_refl _⟩

theorem weaken (b : Budget x m) (h : m ≤ n) : Budget x n := by
  obtain ⟨l,f,p,s,k⟩ := b
  exact ⟨l,f,p,s,Nat.le_trans k h⟩

theorem act (a : Shift) (z : Int) :
    a.weight*z=times a.sign a.n z := by
  by_cases s : a.sign=true <;> simp [Shift.weight,times,s,Int.neg_mul]

theorem gate (g : Gate x y z) (bx : Budget x m) (by' : Budget y n) :
    Budget z (m+n) := by
  obtain ⟨a,b,r,h⟩ := g
  obtain ⟨l,p,pl,el,sl⟩ := bx
  obtain ⟨s,q,ps,es,ss⟩ := by'
  let e := p+q
  obtain ⟨u,eu⟩ := shift_scaled (d:=q+a.n) (m:=e) (e:=a.n)
    (h:=0) (j:=(q:Int)+a.n) a.sign pl el (by omega) (by unfold e;omega)
  obtain ⟨v,ev⟩ := shift_scaled (d:=p+b.n) (m:=e) (e:=b.n)
    (h:=0) (j:=(p:Int)+b.n) b.sign ps es (by omega) (by unfold e;omega)
  let w := l.map (shiftTerm a.sign ((q:Int)+a.n)) ++ s.map (shiftTerm b.sign ((p:Int)+b.n))
  have pw : Proper 0 w := proper_append.mpr ⟨u,v⟩
  have sw : score 0 w = 2^e*(r.weight*z) := by
    rw [←h,act a,act b,Int.mul_add,←eu,←ev]
    exact score_append
  obtain ⟨p1,e1⟩ := shift_repr (j:=0) (h:=0) (d:=0) r.sign pw rfl
  refine ⟨_,e+r.n,p1,?_,?_⟩
  · rw [e1,sw,Int.pow_add 2 e r.n]
    by_cases hs : r.sign=true <;> simp [times,Shift.weight,hs,Int.mul_neg,Int.neg_mul,Int.mul_assoc]
  · simp only [w,List.length_map,List.length_append];omega

theorem negative (b : Budget x m) : Budget (-x) m := by
  obtain ⟨l,p,pl,s,k⟩ := b
  obtain ⟨q,eq⟩ := shift_repr (j:=0) (h:=0) (d:=0) false pl rfl
  exact ⟨_,p,q,by rw [eq,s];simp [times,Int.mul_neg],by simpa using k⟩

end Budget
end Fixed.Ratios
