import FmRadix

/-! One level with a real high coefficient and a heterogeneous list of
mixed blocks. Spacings d, window widths W and power limits V can vary
from block to block. Only the local side-depth limit k is common. -/
namespace FanIn.Mixed
open FanIn.Tail

variable {bs : List Block} {g R x r k time z eps : Nat} {net : Graph}

def StageData (g : Nat) (net : Graph) (time k : Nat) (bs : List Block) : Prop :=
  ∀ b∈bs, ∃ d W V, W≤d ∧ Supplied g net time d W k V b

def wait (k r : Nat) := max k (2*r+1)

theorem stage (hg : 2≤g) (circuit : Circuit g net) (haveX : Ready net time x)
    (sup : StageData g net time k bs) (matchAll : Matches g R bs)
    (small : target g 0 bs≤R) (bound : R<2*multiplier g r bs) :
    ∃ out n, n≤2*r+1 ∧ Extends g net out (n+cost bs) ∧
      Ready out (time+wait k r+duration bs) (multiplier g r bs*x+R) ∧
      Recovered g (startValue g r x R bs) (time+wait k r) out bs ∧
      Pool g (startValue g r x R bs) out (time+wait k r+duration bs) bs := by
  obtain ⟨high,eq⟩ := decompose (x:=x) hg matchAll small bound
  obtain ⟨mid,n,hcost,e,initial⟩ := digits hg circuit haveX high
  have p : ∀ b∈bs, b.Prepared g mid time k := by
    intro b hb
    obtain ⟨_,_,_,dw,h⟩ := sup b hb
    exact (h.prepared dw).lift e
  have head : Ready mid (time+wait k r) (startValue g r x R bs) :=
    initial.later (by unfold wait; omega)
  obtain ⟨out,f,y,h⟩ := segment hg e.legal p (by unfold wait; omega) head
  rw [eq] at y
  exact ⟨out,n,hcost,e.thenDo f,y,h,Recovered.pool h⟩

/-- The coefficient borrowed from the next higher quotient. eps=0
for the very first level and eps=1 for the subsequent levels. -/
def residual (z M eps : Nat) := z%M+(M-eps)

theorem borrowing {M : Nat} (pos : 0<M) (upper : M≤z) (one : eps≤1) :
    M-1≤residual z M eps ∧ residual z M eps<2*M ∧
    M*(z/M-1)+residual z M eps=z-eps := by
  have h := Nat.mod_lt z pos
  have a := Nat.mod_add_div z M
  have b : 1≤z/M := (Nat.le_div_iff_mul_le pos).2 (by simpa using upper)
  have f := Nat.mul_le_mul_left M b
  rw [Nat.mul_one] at f
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  unfold residual
  omega

theorem weight_pos (hg : 2≤g) : 0<weight g bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons _ _ ih => exact Nat.mul_pos (Block.modulus_pos hg) ih

theorem multiplier_pos (hg : 2≤g) : 0<multiplier g r bs :=
  Nat.mul_pos (weight_pos hg) (Nat.pow_pos (by omega : 0<g))

/-- The only numeric size hypothesis on the chosen low-place pattern is
its global strict budget. All local congruences together then suffice. -/
theorem level (hg : 2≤g) (circuit : Circuit g net) (sup : StageData g net time k bs)
    (one : eps≤1) (upper : multiplier g r bs≤z)
    (start : Ready net time (z/multiplier g r bs-1))
    (small : target g 0 bs<multiplier g r bs)
    (matchesAll : Matches g (residual z (multiplier g r bs) eps) bs) :
    ∃ out n, n≤2*r+1 ∧ Extends g net out (n+cost bs) ∧
      Ready out (time+wait k r+duration bs) (z-eps) ∧
      Pool g (startValue g r (z/multiplier g r bs-1)
        (residual z (multiplier g r bs) eps) bs) out (time+wait k r+duration bs) bs := by
  obtain ⟨lo,hi,eq⟩ := borrowing (multiplier_pos hg) upper one
  obtain ⟨out,n,hn,e,v,_,p⟩ := stage hg circuit start sup matchesAll (by omega) hi
  rw [eq] at v
  exact ⟨out,n,hn,e,v,p⟩

end FanIn.Mixed
