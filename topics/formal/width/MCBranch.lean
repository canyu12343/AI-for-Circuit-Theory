import MCPacket

/- One variable per extra node. Its two arms lift old packets with bits
0 and 1 at the new coordinate. -/
namespace Safe.Dyad
open Gap Safe.Block
variable {x y d b : Vec} {w h D : Nat} {L R : Packet} {z : Piece}

def Agree (h : Nat) (x y : Vec) := ∀ i<h, x i=y i

theorem Agree.dot (a : Agree h x y) (c : Agree h d b) :
    Block.dot (List.range h) d x=Block.dot (List.range h) b y := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [dot_succ,dot_succ,a h (by omega),c h (by omega),
      ih (fun i hi => a i (by omega)) (fun i hi => c i (by omega))]

theorem Agree.off (a : Agree h x y) : offset x h=offset y h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [offset,offset,a h (by omega),ih (fun i hi => a i (by omega))]

theorem Agree.keep (a : Agree h x y) (L : Packet) : val h x L=val h y L := by
  have eq : expo₀ h x=expo₀ h y := funext fun _ => a.dot (fun _ _ => rfl)
  rw [val,val,eq,a.off]

theorem extend_preserve (a : Agree h x y)
    (sm : Preserve (List.range (h+1)) D y b) :
    Preserve (List.range h) D x b := by
  intro d lim lo hi
  let d' : Vec := fun i => if i=h then 0 else d i
  have admissible : ∀ i, -2≤d' i ∧ d' i≤2 := by
    intro i
    by_cases eq : i=h
    · simp [d',eq]
    · simpa [d',eq] using lim i
  have other : Agree h d d' := fun i hi => by simp [d',show i≠h by omega]
  have row (v : Vec) : dot (List.range (h+1)) d' v=dot (List.range h) d v := by
    rw [dot_succ,show d' h=0 by simp [d'],Int.zero_mul,Int.add_zero]
    exact (Agree.dot (x:=v) (y:=v) (fun _ _ => rfl) other).symm
  have k := sm d' admissible
  rw [row,row,←a.dot (d:=d) (b:=d) (fun _ _ => rfl)] at k
  exact k lo hi

def setbit (h : Nat) (shift : Bool) (d : Vec) : Vec :=
  fun i => if shift ∧ i=h then 1 else d i
def arm (h : Nat) (s shift : Bool) (z : Piece) : Piece :=
  ⟨flip s z.c,setbit h shift z.d⟩
def join (h : Nat) (s t : Bool) (L R : Packet) : Packet :=
  L.map (arm h s false) ++ R.map (arm h t true)
def gain (shift : Bool) (y : Int) := if shift then y.toNat else (-y).toNat

theorem arm_ok (ok : proper w h z) (s shift : Bool) : proper w (h+1) (arm h s shift z) := by
  obtain ⟨lo,hi,bit⟩ := ok
  have := flip_pm s z.c
  refine ⟨?_,?_,?_⟩
  · simp only [arm];omega
  · simp only [arm];omega
  intro i
  have := bit i
  simp only [arm,setbit]
  split <;> omega

theorem setbit_zero (h : Nat) (d : Vec) : setbit h false d = d := by
  funext i
  simp [setbit]

theorem old_ok (ok : Valid w h L) : Valid w (h+1) L := by
  have le := ok.1
  refine ⟨by rw [Nat.pow_succ];omega,?_⟩
  intro z hz
  simpa [arm,flip,setbit_zero] using arm_ok (ok.2 z hz) false false

theorem join_ok (a : Valid w h L) (b : Valid w h R) (s t : Bool) :
    Valid w (h+1) (join h s t L R) := by
  refine ⟨?_,?_⟩
  · simp only [join,List.length_append,List.length_map,Nat.pow_succ]
    have := a.1
    have := b.1
    omega
  intro z hz
  rcases List.mem_append.mp hz with hl|hr
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact arm_ok (a.2 v hv) _ _
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  exact arm_ok (b.2 v hv) _ _

theorem arm_expo (ok : proper w h z) (s shift : Bool) (x : Vec) :
    expo₀ (h+1) x (arm h s shift z)+offset x (h+1) =
    expo₀ h x z+offset x h+(gain shift (x h):Int) := by
  have agree : Agree h (setbit h shift z.d) z.d := fun i hi => by
    simp [setbit,show i≠h by omega]
  have a : Agree h x x := fun _ _ => rfl
  have zero := (ok.2.2 h).2.2 (Nat.le_refl _)
  simp only [expo₀,arm,dot_succ,a.dot agree,offset]
  cases shift <;> simp only [setbit,gain,Bool.false_eq_true,false_and,ite_false,true_and,
      ite_true,Int.one_mul,zero,Int.zero_mul] <;> omega

theorem arm_val (ok : Valid w h L) (s shift : Bool) (x : Vec) :
    val (h+1) x (L.map (arm h s shift)) = 2^(gain shift (x h)) * flip s (val h x L) := by
  induction L with
  | nil => simp [val,tally,flip]
  | cons z L ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp ok.2
    have tail := ih ⟨by have := ok.1;rw [List.length_cons] at this;omega,ht⟩
    have e : (expo₀ (h+1) x (arm h s shift z)+offset x (h+1)).toNat =
        (expo₀ h x z+offset x h).toNat+gain shift (x h) := by
      rw [arm_expo hz]
      have := valid_clear hz x
      omega
    unfold val at tail ⊢
    rw [List.map_cons,tally,tally,e,Int.pow_add,tail,flip_add,flip_product]
    simp only [arm]
    grind

theorem old_val (ok : Valid w h L) (x : Vec) :
    val (h+1) x L = 2^(-x h).toNat * val h x L := by
  have ident : arm h false false = id := by funext z;simp [arm,setbit_zero,flip]
  have e := arm_val ok false false x
  simpa [ident,gain,flip] using e

theorem join_val (a : Valid w h L) (b : Valid w h R) (s t : Bool) (x : Vec) :
    val (h+1) x (join h s t L R) =
      2^(-x h).toNat * flip s (val h x L) + 2^(x h).toNat * flip t (val h x R) := by
  rw [join,val_append,arm_val a,arm_val b]
  rfl

theorem join_choice {p q r : Nat} (s t : Bool) {c : Int}
    (a : Valid w h L) (b : Valid w h R) (oc : IsOdd c)
    (eq : Eqn (val h x L) (val h x R) c s t p q r) :
    ∃ y : Vec, Agree h x y ∧ ∃ k : Nat, val (h+1) y (join h s t L R)=2^k*c := by
  let y : Vec := fun i => if i=h then (q:Int)-p else x i
  have ag : Agree h x y := fun i hi => by simp [y,show i≠h by omega]
  refine ⟨y,ag,?_⟩
  rw [join_val a b,←ag.keep,←ag.keep]
  have e₁ : min p q + (-y h).toNat=p := by simp only [y,ite_true];omega
  have e₂ : min p q + (y h).toNat=q := by simp only [y,ite_true];omega
  apply odd_scale (p:=min p q) (q:=r) oc
  rw [Int.mul_add,←Int.mul_assoc,←Int.mul_assoc,
      ←Int.pow_add,←Int.pow_add,e₁,e₂]
  exact eq

#print axioms join_val
#print axioms join_choice
#print axioms extend_preserve
end Safe.Dyad
