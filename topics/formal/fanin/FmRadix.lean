import FmDigits

/-!
The local residue checks below are performed from low places to high.
The physical gates constructed in FmBlock run in the reverse order.
Only a single global budget on all positive low-place contributions is
assumed. In particular truncation on natural subtraction never helps.
-/
namespace FanIn.Mixed

def Block.modulus (g : Nat) (b : Block) := radix g b.S b.gs
def Block.payload (g : Nat) (b : Block) := pattern g 0 b.gs+b.terms.sum

def weight (g : Nat) : List Block → Nat
  | [] => 1
  | b::bs => b.modulus g * weight g bs

def strip (g : Nat) : Nat → List Block → Nat
  | R, [] => R
  | R, b::bs => strip g ((R-b.payload g)/b.modulus g) bs

def Matches (g : Nat) : Nat → List Block → Prop
  | _, [] => True
  | R, b::bs => R%b.modulus g=b.payload g%b.modulus g ∧
      Matches g ((R-b.payload g)/b.modulus g) bs

variable {bs : List Block} {b : Block} {g R x y r : Nat}

theorem Block.modulus_pos (hg : 2≤g) : 0<b.modulus g :=
  Nat.mul_pos (Nat.pow_pos (by omega : 0<g)) (Nat.pow_pos (by omega : 0<g-1))

theorem Block.affine :
    b.target g x=b.modulus g*x+b.payload g := Nat.add_assoc _ _ _

theorem affine (bs : List Block) (g x : Nat) :
    target g x bs=weight g bs*x+target g 0 bs := by
  induction bs with
  | nil => simp [target,weight]
  | cons b bs ih =>
    rw [target,target,Block.affine,Block.affine,ih,weight,Nat.mul_add,Nat.mul_assoc,
      Nat.add_assoc]

theorem decode (hg : 2≤g) (matchAll : Matches g R bs) (small : target g 0 bs≤R) :
    R=target g (strip g R bs) bs := by
  induction bs generalizing R with
  | nil => rfl
  | cons b bs ih =>
    rw [target,Block.affine] at small
    have fit : b.payload g ≤ R := by omega
    have full := Nat.mod_add_div (R-b.payload g) (b.modulus g)
    rw [Nat.sub_mod_eq_zero_of_mod_eq matchAll.1,Nat.zero_add] at full
    have room : target g 0 bs≤(R-b.payload g)/b.modulus g := by
      apply Nat.le_of_mul_le_mul_left _ (Block.modulus_pos (b:=b) hg)
      rw [full]
      omega
    rw [target,Block.affine,strip,←ih matchAll.2 room,full,Nat.sub_add_cancel fit]

def multiplier (g r : Nat) (bs : List Block) := weight g bs * g^r
def startValue (g r x R : Nat) (bs : List Block) := g^r*x+strip g R bs

theorem decompose (hg : 2≤g) (matchAll : Matches g R bs) (small : target g 0 bs≤R)
    (bound : R<2*multiplier g r bs) :
    strip g R bs<2*g^r ∧
      target g (startValue g r x R bs) bs=multiplier g r bs*x+R := by
  have eq := decode hg matchAll small
  rw [affine] at eq
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=weight g bs)
    have high : 2*multiplier g r bs=weight g bs*(2*g^r) := by
      unfold multiplier
      ac_rfl
    rw [high] at bound
    omega
  · rw [affine,startValue,Nat.mul_add,Nat.add_assoc,multiplier,Nat.mul_assoc]
    exact congrArg (fun z => weight g bs*(g^r*x)+z) eq.symm

end FanIn.Mixed
