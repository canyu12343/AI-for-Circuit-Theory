import FsTrim

/- Arithmetic and a transposed finite recursion for the quartic.
   The list C starts with one. Each paid coefficient instruction appends
   a+b*h at the front, with the older parent on the unscaled slot. -/
namespace FiniteShift.Transpose
open Order122
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev Phase := Fin 122
abbrev Labels := List Value
abbrev Terms := List (Value × Value)

def add (x y : Value) := rem modulus ((x.val:Int)+y.val)
def mul (x y : Value) := rem modulus ((x.val:Int)*y.val)
def factor (i : Phase) := rem modulus ((2:Int)^i.val)
def rot (i : Phase) (x : Value) := mul (factor i) x

theorem add_rem (x y : Int) :
    add (rem modulus x) (rem modulus y)=rem modulus (x+y) := by
  unfold add
  rw [rem_val,rem_val]
  exact rem_ext (Int.add_emod x y _).symm

theorem mul_rem (x y : Int) :
    mul (rem modulus x) (rem modulus y)=rem modulus (x*y) := by
  unfold mul
  rw [rem_val,rem_val]
  exact rem_ext (Int.mul_emod x y _).symm

theorem add_comm (x y : Value) : add x y=add y x := by
  unfold add
  rw [Int.add_comm]

theorem add_assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  rw [←rem_id x,←rem_id y,←rem_id z,add_rem,add_rem,add_rem,add_rem,Int.add_assoc]

theorem mul_comm (x y : Value) : mul x y=mul y x := by
  unfold mul
  rw [Int.mul_comm]

theorem mul_assoc (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  rw [←rem_id x,←rem_id y,←rem_id z,mul_rem,mul_rem,mul_rem,mul_rem,Int.mul_assoc]

theorem mul_add (x y z : Value) : mul x (add y z)=add (mul x y) (mul x z) := by
  rw [←rem_id x,←rem_id y,←rem_id z,add_rem,mul_rem,mul_rem,mul_rem,add_rem,Int.mul_add]

@[simp] theorem add_zero (x : Value) : add x 0=x := by
  change add x (rem modulus 0)=x
  rw [←rem_id x,add_rem,Int.add_zero]

@[simp] theorem zero_add (x : Value) : add 0 x=x := by rw [add_comm,add_zero]

@[simp] theorem mul_zero (x : Value) : mul x 0=0 := by
  change mul x (rem modulus 0)=rem modulus 0
  rw [←rem_id x,mul_rem,Int.mul_zero]

@[simp] theorem mul_one (x : Value) : mul x 1=x := by
  change mul x (rem modulus 1)=x
  rw [←rem_id x,mul_rem,Int.mul_one]

@[simp] theorem one_mul (x : Value) : mul 1 x=x := by rw [mul_comm,mul_one]

@[simp] theorem rot_zero (x : Value) : rot 0 x=x := one_mul _

theorem rot_comp (i j : Phase) (x : Value) : rot i (rot j x)=rot (i+j) x := by
  unfold rot factor
  rw [←mul_assoc,mul_rem,←Int.pow_add]
  have e : i.val+j.val=(i+j).val ∨ i.val+j.val=(i+j).val+122 := by
    change i.val+j.val=(i.val+j.val)%122 ∨ i.val+j.val=(i.val+j.val)%122+122
    omega
  rcases e with e|e
  · rw [e]
  rw [e,Int.pow_add,←mul_rem,show rem modulus ((2:Int)^122)=1 by decide,mul_one]

theorem rot_sub (i j : Phase) (x : Value) : rot i (rot (j-i) x)=rot j x := by
  rw [rot_comp,show i+(j-i)=j by
    apply Fin.ext
    change (i.val+(122-i.val+j.val)%122)%122=j.val
    omega]

theorem rot_add (i : Phase) (x y : Value) :
    rot i (add x y)=add (rot i x) (rot i y) := mul_add ..

theorem rot_mul (i : Phase) (x y : Value) :
    mul (rot i x) y=mul x (rot i y) := by
  unfold rot
  rw [mul_comm (factor i) x,mul_assoc]

theorem scale (i : Phase) (x : Value) : rot i x=rem modulus ((2:Int)^i.val*x.val) := by
  rw [rot,factor,←mul_rem,rem_id]

theorem step_expand (x u v : Value) (i j : Phase) :
    mul (step i j u v) x=add (mul u (rot i x)) (mul v (rot j x)) := by
  rw [←rot_mul i,←rot_mul j,←mul_comm x (rot i u),←mul_comm x (rot j v),←mul_add,
    mul_comm x,scale,scale,add_rem]
  rfl

/-- A scaled copy of a named coefficient or a bank label. -/
def Atom (C : Labels) (w : Value) : Prop :=
  ∃ a∈C, ∃ i : Phase, w=rot i a

/-- One coefficient instruction. Index zero is the newest coefficient. -/
def Merge (C : Labels) (z : Value) : Prop :=
  ∃ i j : Fin C.length, j.val≤i.val ∧ ∃ k : Phase, z=add (C.get i) (rot k (C.get j))

inductive Built : Labels → Prop
  | start : Built [1]
  | push {C : Labels} {z : Value} (built : Built C) (next : Merge C z) : Built (z::C)

variable {C D E : Labels} {x y z t : Value} {n : Nat} {Z : Terms}

theorem Atom.base (h : x∈C) : Atom C x := ⟨_,h,0,(rot_zero _).symm⟩

theorem Atom.rotate (a : Atom C x) (i : Phase) : Atom C (rot i x) := by
  obtain ⟨y,m,j,rfl⟩:=a
  exact ⟨y,m,i+j,rot_comp ..⟩

theorem Atom.extend (h : Atom C x) (sub : C⊆D) : Atom D x := by
  obtain ⟨y,m,e⟩:=h
  exact ⟨_,sub m,e⟩

theorem merge_pair (a : Atom C x) (b : Atom C y) :
    ∃ z, Merge C z ∧ Atom (z::C) (add x y) := by
  obtain ⟨u,m,i,rfl⟩:=a
  obtain ⟨v,n,j,rfl⟩:=b
  obtain ⟨k,hk⟩:=List.mem_iff_get.mp m
  obtain ⟨l,hl⟩:=List.mem_iff_get.mp n
  by_cases e : l.val≤k.val
  · refine ⟨add u (rot (j-i) v),⟨k,l,e,j-i,by rw [hk,hl]⟩,_,List.mem_cons_self,i,?_⟩
    rw [rot_add,rot_sub]
  refine ⟨add v (rot (i-j) u),⟨l,k,by omega,i-j,by rw [hk,hl]⟩,_,List.mem_cons_self,j,?_⟩
  rw [rot_add,rot_sub,add_comm]

/-- n further terminal occurrences in addition to the distinguished pair. -/
def Fill (E C : Labels) : Nat → Value → Prop
  | 0,w => w=0
  | n+1,w => ∃ i : Fin C.length,∃ a b : Value,Atom E a ∧
      w=add (mul (C.get i) a) b ∧ Fill E C n b

def End (E C : Labels) (n : Nat) (t : Value) : Prop :=
  ∃ x y w : Value, Atom E x ∧ Atom E y ∧ Fill E C n w ∧
    t=add (mul (C.headD 1) x) (add (mul (C.headD 1) y) w)

def Scan (E : Labels) (t : Value) : Nat → Labels → Prop
  | 0,C => End E C 0 t
  | n+1,C => End E C (n+1) t ∨ ∃ z : Value, Merge C z ∧ Scan E t n (z::C)

instance atomDec (C : Labels) (x : Value) : Decidable (Atom C x) := by
  unfold Atom
  infer_instance

instance mergeDec (C : Labels) (x : Value) : Decidable (Merge C x) := by
  unfold Merge
  infer_instance

def fillDec (E C : Labels) : (n : Nat) → (x : Value) → Decidable (Fill E C n x)
  | 0,x => by rw [Fill];infer_instance
  | n+1,x => by
    rw [Fill]
    letI : ∀ v : Value,Decidable (Fill E C n v) := fillDec E C n
    infer_instance

instance endDec (E C : Labels) (n : Nat) (x : Value) : Decidable (End E C n x) := by
  unfold End
  letI : ∀ v : Value,Decidable (Fill E C n v) := fillDec E C n
  infer_instance

def scanDec (E : Labels) (x : Value) : (n : Nat) → (C : Labels) → Decidable (Scan E x n C)
  | 0,C => by rw [Scan];infer_instance
  | n+1,C => by
    rw [Scan]
    letI : ∀ D : Labels,Decidable (Scan E x n D) := scanDec E x n
    infer_instance

theorem Scan.finish (h : End E C n t) : Scan E t n C := by
  cases n with
  | zero => rw [Scan];exact h
  | succ n => rw [Scan];exact .inl h

theorem rewind (b : Built C) (h : Scan E t n C) :
    Scan E t (C.length+n-1) [1] := by
  induction b generalizing n with
  | start => simpa [Nat.add_comm] using h
  | @push C x prior m ih =>
    have s : Scan E t (n+1) C := by rw [Scan];exact .inr ⟨x,m,h⟩
    rw [List.length_cons,show C.length+1+n=C.length+(n+1) by omega]
    exact ih s

#print axioms merge_pair
#print axioms rewind
end FiniteShift.Transpose
