import Descent

namespace Safe.Block
variable {ι α : Type} {D h w M : Nat} {l s t dom : List ι} {i : ι}
  {x y z : ι → Int}

/-- Integer solution bound using boxes. For h>0 this is
    (3 D/2) (2h)^h. Only D depends on the bit width at fixed h. -/
def boxBound (h D : Nat) := h*(3*D)*(2*h)^(h-1)

theorem Preserve.refl (dom : List ι) (D : Nat) (x : ι → Int) :
    Preserve dom D x x := fun _ _ _ _ => rfl

theorem Preserve.trans (p : Preserve dom D x y) (r : Preserve dom D y z) :
    Preserve dom D x z := by
  intro a ok lo hi
  have eq := p a ok lo hi
  exact (r a ok (by omega) (by omega)).trans eq

theorem dot_zero (dom : List ι) (a : ι → Int) : dot dom a (fun _ => 0) = 0 := by
  induction dom with
  | nil => rfl
  | cons _ _ ih => simp [dot,ih]

theorem contract (pos : 0<D) (bound : ∀ j ∈ s++i::t, (x j).natAbs≤M)
    (hit : (x i).natAbs=M) (big : boxBound (s++i::t).length D<M) :
    ∃ y, Preserve (s++i::t) D x y ∧ ∀ j ∈ s++i::t, (y j).natAbs<M := by
  let h := s.length+t.length
  let p := 2*(h+1)
  have len : (s++i::t).length=h+1 := by simp [h,Nat.add_assoc]
  rw [len,boxBound,Nat.succ_sub_one] at big
  have hp : 0<p := by unfold p;omega
  have hm : 0<M := by omega
  obtain ⟨q,lo,hi,d,zero,good⟩ := exceptional hp hm s t hit
  have le : q≤M := by
    have l := Nat.le_mul_of_pos_left ((2*(h+1))^h) (by
      exact Nat.mul_pos (by omega : 0<h+1) (by omega : 0<3*D))
    have hq : q≤(2*(h+1))^h := hi
    omega
  refine ⟨diff x d,?_,?_⟩
  · intro a ha al ah
    have eps := short_error zero good ha
    have bd : (dot (s++i::t) a x).natAbs≤3*D := by omega
    have z := orthogonal (h:=h) eps hi bd big
    rw [dot_sub,z,Int.sub_zero]
  intro j hj
  have e : (dev p q M x d j).natAbs<M := by
    rcases List.mem_append.mp hj with ins|rest
    · exact good j (List.mem_append_left _ ins)
    rcases List.mem_cons.mp rest with eq|int
    · rw [eq,zero];exact hm
    · exact good j (List.mem_append_right _ int)
  exact shrink_coord hp lo le (bound j hj) e

theorem small_aux (l : List ι) (pos : 0<D) (M : Nat) (x : ι → Int)
    (bound : ∀ i∈l, (x i).natAbs≤M) :
    ∃ y, Preserve l D x y ∧ ∀ i∈l, (y i).natAbs≤boxBound l.length D := by
  induction M generalizing x with
  | zero =>
    exact ⟨x,.refl _ _ _,fun i hi => by have := bound i hi;omega⟩
  | succ n ih =>
    by_cases done : n+1≤boxBound l.length D
    · exact ⟨x,.refl _ _ _,fun i hi => Nat.le_trans (bound i hi) done⟩
    by_cases hit : ∃ i ∈ l, (x i).natAbs=n+1
    · obtain ⟨i,hi,eq⟩ := hit
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hi
      obtain ⟨y,pr,sh⟩ := contract pos bound eq (by omega)
      obtain ⟨z,qr,bz⟩ := ih y (fun j hj => Nat.le_of_lt_succ (sh j hj))
      exact ⟨z,pr.trans qr,bz⟩
    apply ih x
    intro i hi
    have := bound i hi
    have : (x i).natAbs ≠ n+1 := fun e => hit ⟨i,hi,e⟩
    omega

theorem bounded_list (l : List ι) (x : ι → Int) :
    ∃ M, ∀ i∈l, (x i).natAbs≤M := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons i t ih =>
    obtain ⟨M,ok⟩ := ih
    exact ⟨(x i).natAbs+M,List.forall_mem_cons.mpr ⟨by omega,
      fun j hj => by have := ok j hj;omega⟩⟩

theorem small (dom : List ι) (D : Nat) (x : ι → Int) :
    ∃ y, Preserve dom D x y ∧ ∀ i∈dom, (y i).natAbs≤boxBound dom.length D := by
  by_cases pos : 0<D
  · obtain ⟨M,h⟩ := bounded_list dom x
    exact small_aux dom pos M x h
  refine ⟨fun _ => 0,?_,by simp⟩
  intro a _ lo hi
  rw [dot_zero]
  omega

/-- One common vector suffices for every admissible target equation.
The private shifts can be chosen separately for each equation. -/
theorem uniform (dom : List ι) (w : Nat) (x : ι → Int) :
    ∃ x', (∀ i∈dom, (x' i).natAbs≤boxBound dom.length (w+dom.length)) ∧
      ∀ (l : List α) (c : α → Int) (g : α → Group) (d : α → ι → Int) (δ : Group → Int),
      (∀ t∈l, -(2:Int)^w < c t ∧ c t < 2^w) →
      l.length≤2^(dom.length+1)+1 → Paths l g d → Zero c (expo dom g d x δ) l →
      ∃ δ' : Group → Int, δ' Group.root=0 ∧ Zero c (expo dom g d x' δ') l := by
  obtain ⟨x',sm,b⟩ := small dom (w+dom.length) x
  exact ⟨x',b,fun _ _ _ _ _ hc len paths z => target hc len paths sm z⟩

#print axioms small
#print axioms uniform
end Safe.Block
