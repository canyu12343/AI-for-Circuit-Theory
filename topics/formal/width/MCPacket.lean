import MCInstall
import SmallPoint

/- A packet is a signed path expansion. After multiplying by 2^offset,
all exponents become natural numbers, so evaluation only needs integers. -/
namespace Safe.Dyad
open Gap Safe.Block
abbrev Vec := Nat → Int

structure Piece where
  c : Int
  d : Vec

abbrev Packet := List Piece

def bits (h : Nat) (d : Vec) := ∀ i, 0≤d i ∧ d i≤1 ∧ (h≤i → d i=0)
def proper (w h : Nat) (z : Piece) := -(2:Int)^w<z.c ∧ z.c<2^w ∧ bits h z.d
def Valid (w h : Nat) (L : Packet) := L.length≤2^h ∧ ∀ z∈L, proper w h z

def offset (x : Vec) : Nat → Int
  | 0 => 0
  | h+1 => offset x h + ↑(-x h).toNat

def expo₀ (h : Nat) (x : Vec) (z : Piece) := dot (List.range h) z.d x

def val (h : Nat) (x : Vec) (L : Packet) := tally Piece.c (expo₀ h x) (offset x h) L

variable {x y d : Vec} {w h B : Nat} {L R : Packet} {z : Piece}

theorem dot_succ (x d : Vec) (h : Nat) :
    dot (List.range (h+1)) d x = dot (List.range h) d x + d h * x h := by
  simp only [List.range_succ,dot_append,dot,Int.add_zero]

theorem offset_nonneg (x : Vec) (h : Nat) : 0≤offset x h := by
  induction h with
  | zero => exact Int.le_refl _
  | succ h ih => rw [offset];omega

theorem span {d x : Vec} (h : Nat) (ok : ∀ i, 0≤d i ∧ d i≤1)
    (b : ∀ i<h, (x i).natAbs≤B) :
    0≤dot (List.range h) d x+offset x h ∧ dot (List.range h) d x+offset x h≤(h*B:Nat) := by
  induction h with
  | zero => simp [dot,offset]
  | succ h ih =>
    have lo := ih (fun i hi => b i (by omega))
    have hi := b h (by omega)
    have opt := ok h
    have eq : d h=0 ∨ d h=1 := by omega
    rw [dot_succ,offset,Nat.succ_mul]
    rcases eq with e|e <;> rw [e] <;> omega

theorem valid_clear (hz : proper w h z) (x : Vec) : 0≤expo₀ h x z+offset x h := by
  obtain ⟨B,b⟩ := bounded_list (List.range h) x
  exact (span (d:=z.d) h (fun i => ⟨(hz.2.2 i).1,(hz.2.2 i).2.1⟩)
    (fun i hi => b i (List.mem_range.mpr hi))).1

theorem val_bound (ok : Valid w h L) (b : ∀ i<h, (x i).natAbs≤B) :
    -(2:Int)^(w+h+h*B) < val h x L ∧ val h x L < 2^(w+h+h*B) := by
  let P := pack Piece.c (expo₀ h x) (expo₀ h x) (offset x h) (offset x h)
  have clip : Bounded w (L.map P) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact ⟨(ok.2 t ht).1,(ok.2 t ht).2.1⟩
  have ex : ∀ a∈L.map P, a.old≤h*B := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    have bits' := (ok.2 t ht).2.2
    have hh := (span (d:=t.d) h (fun i => ⟨(bits' i).1,(bits' i).2.1⟩) b).2
    simp only [P,pack,expo₀]
    omega
  have bound := mass clip ex
  have e : eval Atom.old (L.map P) = val h x L :=
    (packed Piece.c (expo₀ h x) (expo₀ h x) (offset x h) (offset x h) L).1
  simp only [e,List.length_map] at bound
  have hl : (L.length:Int) ≤ 2^h := by
    have hm := Int.ofNat_le.mpr ok.1
    rw [Int.natCast_pow] at hm
    exact hm
  have v := pow_pos (w+h*B)
  have m := Int.mul_le_mul_of_nonneg_right hl (by omega : (0:Int)≤2^(w+h*B)-1)
  have p := pow_pos h
  rw [Int.mul_sub ((2:Int)^h),Int.mul_one] at m
  rw [show w+h+h*B=h+(w+h*B) by omega, Int.pow_add]
  omega

theorem tally_append {α : Type} (c e : α → Int) (k : Int) (A B : List α) :
    tally c e k (A++B)=tally c e k A+tally c e k B := by
  induction A with
  | nil => simp [tally]
  | cons z t ih => rw [List.cons_append,tally,tally,ih,Int.add_assoc]

theorem val_append (h : Nat) (x : Vec) (L R : Packet) :
    val h x (L++R)=val h x L + val h x R := tally_append _ _ _ L R

def anchor (a : Int) : Packet := [⟨a,fun _ => 0⟩]
theorem anchor_valid {a : Int} (p : 0<a) (hi : a<2^w) (h : Nat) :
    Valid w h (anchor a) := by
  have := pow_pos w
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro z hz
  have e : z=⟨a,fun _ => 0⟩ := List.mem_singleton.mp hz
  rw [e]
  exact ⟨by simp;omega,hi,fun _ => by simp⟩

theorem dot_root (h : Nat) (x : Vec) : dot (List.range h) (fun _ => 0) x=0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [dot_succ,ih];simp

theorem anchor_val (a : Int) (x : Vec) (h : Nat) :
    val h x (anchor a)=2^(offset x h).toNat*a := by
  simp [val,tally,expo₀,anchor,dot_root,Int.mul_comm]

theorem anchor_have {a : Int} {m : List Int} (ha : a∈1::m) (x : Vec) (h : Nat) :
    Have m (val h x (anchor a)) := by
  rw [anchor_val]
  exact .inr ⟨a,ha,_,.inl rfl⟩

#print axioms val_bound
end Safe.Dyad
