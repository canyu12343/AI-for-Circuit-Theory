import RootPowers

/-!
Extract the second moment of the exponent classes. In the language of
polynomials, this is the second derivative with respect to log t. Here it
is just the coefficient functional weighted by the square of the exponent.
-/

namespace RootThree

def W (c d : Rat) : Rat := c*c - c*d + d*d
def A (a c d : Rat) : Rat := W c d + 3*a*d
def B (a c d : Rat) : Rat := -W c d - 3*a*(c-d)
def C (a c d : Rat) : Rat := W c d - 3*a*c

theorem W_ne {c : Rat} (hc : c ≠ 0) (d : Rat) : W c d ≠ 0 := by
  have z := square_nonnegative (c-2*d)
  have y := Rat.lt_of_le_of_ne (square_nonnegative c) (Ne.symm (prod_ne hc hc))
  unfold W
  grind only

theorem AminusBplusC (a c d : Rat) :
    A a c d - B a c d + C a c d = 3*W c d := by
  unfold A B C
  grind only

theorem AplusBplusC (a c d : Rat) :
    A a c d + B a c d + C a c d = W c d - 6*a*(c-d) := by
  unfold A B C
  grind only

def Moment (f g h k : Mon) (v : Seq) : Prop :=
  ∀ n : Int, C f.s h.s k.s * v n +
    B f.s h.s k.s * (g.r*v (n+g.s)) +
    A f.s h.s k.s * (g.r*g.r*v (n+g.s+g.s)) = 0

theorem Vanishes.moment {f g h k : Mon} {v : Seq}
    (p : Vanishes f g h k) (sf : Shift f.s (-f.r) v)
    (sh : Shift h.s h.r v) (sk : Shift k.s k.r v) :
    Moment f g h k v := by
  intro n
  have fs : f.act v = Mon.scale (-1) v := Shift.negAct sf
  have hs : h.act v = v := Shift.act sh
  have ks : k.act v = v := Shift.act sk
  have q := p.sample v (fun i => (i:Rat)*(i:Rat)) n
  simp only [expanded, Mon.act_mul, fs, hs, ks, Mon.act_scale] at q
  simp only [Mon.mul_s, Rat.intCast_add, Mon.act, Mon.scale] at q
  unfold A B C W
  grind only

end RootThree
