import FsDualProof

/- Produce the finite list of coefficient schedules directly in Lean.
   Numbers in a schedule run from oldest (0) to newest. The semantic
   list of available coefficients retains the reverse storage order. -/
namespace FiniteShift.Transpose
open Order122
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

def atOld (C : Labels) (j : Nat) : Value :=
  if h:C.length-1-j<C.length then C.get ⟨C.length-1-j,h⟩ else 0

theorem old_ref (C : Labels) (i : Fin C.length) :
    atOld C (C.length-1-i.val)=C.get i := by
  unfold atOld
  rw [dite_eq_left (by omega)]
  congr 1
  exact Fin.ext (by simp only;omega)

theorem newest {C : Labels} {j : Nat} (h : j+1=C.length) :
    atOld C j=C.headD 1 := by
  cases C with
  | nil => simp at h
  | cons x C =>
    rw [List.length_cons] at h
    have e : j=C.length:=by omega
    subst j
    have p:=old_ref (x::C) ⟨0,by simp⟩
    simpa using p

def insertIndex (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::l => if j≤i then i::j::l else j::insertIndex i l

theorem insert_perm (i : Nat) (l : List Nat) : List.Perm (i::l) (insertIndex i l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons j l ih =>
    rw [insertIndex]
    split
    · exact List.Perm.refl _
    exact (List.Perm.swap ..).trans (.cons j ih)

def tails (size : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => ((List.range size).flatMap (fun i=>(tails size n).map (insertIndex i))).eraseDups

def Tail (E C : Labels) : List Nat → Value → Prop
  | [],x => x=0
  | i::l,x => ∃ a b : Value,Atom E a ∧ x=add (mul (atOld C i) a) b ∧ Tail E C l b

variable {E C : Labels} {n : Nat} {x y z t : Value} {I J : List Nat}

theorem tail_perm (p : List.Perm I J) (h : Tail E C I x) : Tail E C J x := by
  induction p generalizing x with
  | nil => exact h
  | cons i _ ih =>
    rw [Tail] at h ⊢
    obtain ⟨a,b,u,e,f⟩:=h
    exact ⟨a,b,u,e,ih f⟩
  | swap i j l =>
    rw [Tail] at h ⊢
    obtain ⟨a,b,u,e,f⟩:=h
    rw [Tail] at f
    obtain ⟨c,d,v,g,k⟩:=f
    refine ⟨c,add (mul (atOld C j) a) d,v,?_,?_⟩
    · rw [e,g,add_swap]
    rw [Tail]
    exact ⟨a,d,u,rfl,k⟩
  | trans _ _ ih ij => exact ij (ih h)

theorem tail_coverage (h : Fill E C n x) :
    ∃ I∈tails C.length n,Tail E C I x := by
  induction n generalizing x with
  | zero =>
    rw [Fill] at h
    exact ⟨[],List.mem_cons_self,h⟩
  | succ n ih =>
    rw [Fill] at h
    obtain ⟨i,a,b,u,e,f⟩:=h
    obtain ⟨I,m,w⟩:=ih f
    let j:=C.length-1-i.val
    refine ⟨insertIndex j I,?_,tail_perm (insert_perm j I) ?_⟩
    · rw [tails,List.mem_eraseDups]
      exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by unfold j;omega),
        List.mem_map.mpr ⟨I,m,rfl⟩⟩
    rw [Tail]
    exact ⟨a,b,u,by rw [show atOld C j=C.get i from old_ref ..];exact e,w⟩

def PairSum (E : Labels) (v : Value) : Prop :=
  ∃ x y : Value, Atom E x ∧ Atom E y ∧ v=add x y

def TripleSum (E : Labels) (v : Value) : Prop :=
  ∃ x y : Value, PairSum E x ∧ Atom E y ∧ v=add x y

/-- Combine a residual pair or triple of identical references.
    Unequal references retain their independent leaves. -/
def Rest (E C : Labels) : List Nat → Value → Prop
  | [i,j],w => if i=j then ∃ a,PairSum E a ∧ w=mul (atOld C i) a
                else Tail E C [i,j] w
  | [i,j,k],w => if i=j ∧ j=k then ∃ a,TripleSum E a ∧ w=mul (atOld C i) a
                  else Tail E C [i,j,k] w
  | l,w => Tail E C l w

theorem residual (h : Tail E C I x) : Rest E C I x := by
  match I with
  | [] => exact h
  | [_] => exact h
  | [i,j] =>
    rw [Rest]
    split
    next u =>
      subst j
      rw [Tail] at h
      obtain ⟨a,b,ea,e,f⟩:=h
      rw [Tail] at f
      obtain ⟨c,d,ec,q,k⟩:=f
      rw [Tail] at k
      exact ⟨add a c,⟨a,c,ea,ec,rfl⟩,by rw [e,q,k,add_zero,mul_add]⟩
    exact h
  | [i,j,k] =>
    rw [Rest]
    split
    next u =>
      obtain ⟨u,v⟩:=u
      subst k
      subst j
      rw [Tail] at h
      obtain ⟨a,b,ea,e,f⟩:=h
      rw [Tail] at f
      obtain ⟨c,d,ec,q,w⟩:=f
      rw [Tail] at w
      obtain ⟨s,t,es,y,z⟩:=w
      rw [Tail] at z
      exact ⟨add (add a c) s,⟨_,s,⟨a,c,ea,ec,rfl⟩,es,rfl⟩,
        by rw [e,q,y,z,add_zero,mul_add,mul_add,add_assoc]⟩
    exact h
  | _::_::_::_::_ => exact h

def third (C : Labels) (I : List Nat) := I.headD C.length + 1=C.length

instance thirdDec (C : Labels) (I : List Nat) : Decidable (third C I) := by
  unfold third
  infer_instance

/-- The suffix table is P or D. The remainder has at most three terms
    in all the jobs generated below. -/
def Endpoint (E C : Labels) (I : List Nat) (t : Value) : Prop :=
  ∃ a b : Value,(if third C I then TripleSum E a else PairSum E a) ∧
    Rest E C (if third C I then I.tail else I) b ∧ t=add (mul (C.headD 1) a) b

theorem endpoint_of (hx : Atom E x) (hy : Atom E y) (tail : Tail E C I z)
    (e : t=add (mul (C.headD 1) x) (add (mul (C.headD 1) y) z)) :
    Endpoint E C I t := by
  by_cases d:third C I
  · cases I with
    | nil => simp [third] at d
    | cons i J =>
      have s:i+1=C.length:=d
      rw [Tail] at tail
      obtain ⟨v,w,hv,f,r⟩:=tail
      refine ⟨add (add x y) v,w,?_,?_,?_⟩
      · rw [ite_eq_left d]
        exact ⟨_,v,⟨x,y,hx,hy,rfl⟩,hv,rfl⟩
      · rw [ite_eq_left d]
        exact residual r
      rw [e,f,newest s,mul_add,mul_add,add_assoc,add_assoc]
  refine ⟨add x y,z,?_,?_,?_⟩
  · rw [ite_eq_right d]
    exact ⟨x,y,hx,hy,rfl⟩
  · rw [ite_eq_right d]
    exact residual tail
  rw [e,mul_add,add_assoc]

#print axioms tail_coverage
#print axioms endpoint_of
end FiniteShift.Transpose
