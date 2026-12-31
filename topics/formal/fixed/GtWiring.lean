import GtPorts

namespace Fixed.Tri.Sweep.Ledger
variable {m i j : Nat} {A : Port → Int} {G : Low.Op} {N : Net} {a : Port}

def read (N : Net) : Port → Int
  | (.unit,_) => 1
  | (.seed,i) => N.S i
  | (.f,i) => (N.pad i).f
  | (.g,i) => (N.pad i).g
  | (.k,i) => (N.pad i).k
  | (.y,i) => N.Y i
  | (.x,i) => N.X (i+1)
  | (.lo,i) => (N.pad i).left
  | (.hi,i) => (N.pad i).right
  | (.common,_) => N.R
  | (.pair,i) => N.L i
  | (.left,j) => (N.test j).left
  | (.right,j) => (N.test j).right
  | (.pad,i) => (N.pad i).out
  | (.lock,i) => N.Z i
  | (.result,j) => (N.test j).last

def unpack (A : Port → Int) : Net where
  S i := A (.seed,i)
  X i := A (varX i)
  Y i := A (.y,i)
  pad i := ⟨A (.f,i),A (.g,i),A (.k,i),A (.lo,i),A (.hi,i),A (.pad,i)⟩
  R := A (.common,0)
  L i := A (.pair,i)
  Z i := A (.lock,i)
  test j := ⟨A (.left,j),A (.right,j),A (.result,j)⟩

theorem round (h : A unit=1) (ha : a∈unit::ports m) : read (unpack A) a=A a := by
  rcases List.mem_cons.mp ha with rfl|q
  · exact h.symm
  obtain ⟨t,i⟩:=a
  have hw := activity.mp q
  cases t <;> first | rfl | skip
  · exact (Nat.not_lt_zero _ hw).elim
  have p : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hw)
  subst i
  rfl

def Board (G : Low.Op) (A : Port → Int) (m : Nat) :=
  ∀ p∈ports m, G (A (parents p).1) (A (parents p).2) (A p)

theorem varx (h : N.X 0=N.S 2) (i : Nat) : read N (varX i)=N.X i := by
  cases i
  · exact h.symm
  rfl

theorem varv (h : N.X 0=N.S 2) (i : Nat) : read N (varV i)=N.V i := by
  unfold varV Net.V
  split
  · exact varx h _
  rfl

theorem edge (g : N.Run G m) (hj : j<2*m) :
    Low.Test G (N.test j) (N.V j) (N.V j) (N.X (j/2+1)) (N.S (j+3)) := by
  rcases Nat.mod_two_eq_zero_or_one j with a|a
  · obtain ⟨i,rfl⟩ : ∃ i, j=2*i := ⟨j/2,by omega⟩
    rw [Net.Ve,show 2*i/2=i by omega]
    exact g.even i (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, j=2*i+1 := ⟨j/2,by omega⟩
  rw [Net.Vo,show (2*i+1)/2=i by omega]
  exact g.odd i (by omega)

theorem on_board (g : N.Run G m) : Board G (read N) m := by
  rintro ⟨t,i⟩ h
  have b := activity.mp h
  cases t <;> simp only [count] at b
  · exact (Nat.not_lt_zero i b).elim
  · exact g.source i b
  · exact (g.install i b).one
  · exact (g.install i b).two
  · exact (g.install i b).three
  · exact g.newY i b
  · exact g.newX i b
  · exact (g.install i b).l
  · exact (g.install i b).r
  · exact g.shared
  · simp only [parents,varx g.beginX]
    exact g.pair i b
  · simp only [parents,varv g.beginX]
    exact (edge g b).1
  · simp only [parents,varx g.beginX]
    exact (edge g b).2.1
  · exact (g.install i b).o
  · exact g.lock i b
  exact (edge g b).2.2

theorem restore (g : Board G (read N) m) (q : N.X 0=N.S 2) : N.Run G m := by
  have b (t : Tag) (i) (hi : i<count m t) := g (t,i) (activity.mpr hi)
  have test (j) (h : j<2*m) :
      Low.Test G (N.test j) (N.V j) (N.V j) (N.X (j/2+1)) (N.S (j+3)) := by
    have l := b .left j h
    have r := b .right j h
    simp only [parents,varv q,varx q] at l r
    exact ⟨l,r,b .result j h⟩
  refine ⟨b .seed,q,?_,b .common 0 (Nat.lt_succ_self _),b .y,b .x,?_,b .lock,?_,?_⟩
  · exact fun t h => ⟨b .f _ h,b .g _ h,b .k _ h,b .lo _ h,b .hi _ h,b .pad _ h⟩
  · intro i h
    have f := b .pair i h
    simp only [parents,varx q] at f
    exact f
  · intro i h
    have a := test (2*i) (by omega)
    rwa [Net.Ve,show 2*i/2=i by omega] at a
  intro i h
  have a := test (2*i+1) (by omega)
  rwa [Net.Vo,show (2*i+1)/2=i by omega] at a

theorem of_board (h : A unit=1) (g : Board G A m) : (unpack A).Run G m := by
  refine restore ?_ rfl
  intro a ha
  rw [round h (valid ha).1,round h (valid ha).2,round h (List.mem_cons_of_mem unit ha)]
  exact g a ha

#print axioms on_board
#print axioms of_board
end Fixed.Tri.Sweep.Ledger
