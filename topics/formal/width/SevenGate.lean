import SevenCodec
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {M J H X : Int} {w k l r s t i book : Nat} {g : Mesh.Grid}
  {m : Marks} {z : Mesh.Aff} {a B C d : Int}
variable {x y u v : Nat} {dyn : Bool}

def blend (side a b x z y w : Nat) :=
  if side == 0 then a == x+y && b == z+w
  else if side == 1 then a+y == x && b+w == z
  else a+x == y && b+z == w

theorem lin_add (x y z w k : Nat) :
    lin (x+y) (z+w) k=lin x z k + lin y w k := by
  unfold lin
  rw [Int.natCast_add,Int.natCast_add]
  grind

theorem blend_sound {side a b x z y w : Nat} (yes : blend side a b x z y w) (k : Nat) :
    lin a b k=lin x z k+lin y w k ∨ lin a b k=lin x z k-lin y w k ∨
    lin a b k=lin y w k-lin x z k := by
  unfold blend at yes
  split at yes
  · simp only [Bool.and_eq_true,beq_iff_eq] at yes
    exact .inl (by rw [yes.1,yes.2,lin_add])
  split at yes
  · simp only [Bool.and_eq_true,beq_iff_eq] at yes
    right;left;rw [←yes.1,←yes.2,lin_add];omega
  simp only [Bool.and_eq_true,beq_iff_eq] at yes
  right;right;rw [←yes.1,←yes.2,lin_add];omega

def scaleCheck (dyn : Bool) (side exp z x y : Nat) :=
  let mul := 2^(exp+1)
  let a := mul*fst z
  let b := if dyn then a else mul*inc z
  (!dyn || inc z == 0) && blend side a b (fst x) (inc x) (fst y) (inc y)

theorem scale_sound {side exp z : Nat} (yes : scaleCheck dyn side exp z x y) (k : Nat) :
    Sc (atPower z k) (atPower x k) (atPower y k) := by
  simp only [scaleCheck,Bool.and_eq_true] at yes
  have h := blend_sound yes.2 k
  cases dyn with
  | false =>
    refine ⟨exp+1,by omega,?_⟩
    have e : 2^(exp+1)*atPower z k =
        lin (2^(exp+1)*fst z) (2^(exp+1)*inc z) k := by
      unfold atPower lin
      simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
      grind
    rw [e];exact h
  | true =>
    have vz : inc z=0 := by simpa using yes.1
    refine ⟨exp+1+k,by omega,?_⟩
    have e : 2^(exp+1+k)*atPower z k =
        lin (2^(exp+1)*fst z) (2^(exp+1)*fst z) k := by
      unfold atPower lin
      rw [vz,Int.pow_add]
      simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int]
      grind
    rw [e];exact h

def testSmall (book token x y z : Nat) :=
  let a := tag book x
  let b := tag book y
  let c := tag book z
  let dyn := (token &&& 33554432) != 0
  let shifted := (token &&& 67108864) != 0
  let side := (token >>> 27) &&& 3
  let exp := (token >>> 21) &&& 15
  x != 0 && y != 0 && z != 0 && valid a && valid b && valid c &&
    (if shifted then scaleCheck dyn side exp a b c else scaleCheck dyn side exp c a b)

theorem small_sound {token z : Nat} (yes : testSmall book token x y z) (J : Int) (k : Nat) :
    Gate (decode book J k x) (decode book J k y) (decode book J k z) := by
  simp only [testSmall,Bool.and_eq_true,bne_iff_ne] at yes
  obtain ⟨⟨⟨⟨⟨⟨nx,ny⟩,nz⟩,a⟩,b⟩,c⟩,sc⟩ := yes
  rw [decoded nx a,decoded ny b,decoded nz c]
  split at sc
  · exact .inl (scale_sound sc k)
  exact .inr (.inr (scale_sound sc k))

def inRows (m : Marks) (x y : Nat) :=
  m.rows.any (fun p => p.1==x && p.2==y || p.2==x && p.1==y)

theorem rows_sound (inst : Mesh.Instance g w M J H a B C d) (ok : agrees book m g)
    (yes : inRows m x y) :
    Gate (decode book J (w-9) x) (decode book J (w-9) y) J := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp yes
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  rcases e with ⟨e,f⟩|⟨e,f⟩ <;> subst x <;> subst y
  · exact table_gate inst ok _ hp
  exact (table_gate inst ok _ hp).swap

def legal (book : Nat) (m : Marks) (token : Nat) :=
  let x := arg1 token
  let y := arg2 token
  let z := out token
  if x==0 then inRows m y z
  else if z==0 then inRows m x y
  else testSmall book token x y z

theorem legal_ok (inst : Mesh.Instance g w M J H a B C d) (ok : agrees book m g) :
    Oracle (decode book J (w-9)) (legal book m) := by
  intro token yes
  simp only [legal,beq_iff_eq] at yes
  split at yes
  next h =>
    rw [h]
    exact gate_pivot (rows_sound inst ok yes)
  split at yes
  next h =>
    rw [h]
    exact rows_sound inst ok yes
  exact small_sound yes J (w-9)

theorem toTable (inst : Mesh.Instance g w M J H a B C d) (ok : agrees book m g) :
    Table m (decode book J (w-9)) M J H (legal book m) := by
  have v := ok
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at v
  exact ⟨decode_one v.1.1.1.1.1,decode_small inst book,table_coverage inst ok,legal_ok inst ok⟩

#print axioms toTable
end Safe.Seven.Check
