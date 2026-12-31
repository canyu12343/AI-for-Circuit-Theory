import BcTally

namespace WordBits
set_option maxHeartbeats 1800000
variable {a n k w R δ i:Nat} {l g:Net} {c:Cell} {f:Cell→Int}

/-- Saturate the shift saving at the chosen nonnegative MSB index.
    delta = 0 is the magnitude bit length. delta = 1 uses zero-based
    indexing. The carry is still computed by the strict two-input test. -/
def clipped (n δ:Nat) (c:Cell) : Int :=
  (↑(msb n c.z-δ):Int)+1-(↑(min (gain n c) (msb n c.z-δ)):Int)-carry n c

theorem saturated (n δ:Nat) (c:Cell) : 0≤clipped n δ c := by
  have:=Nat.min_le_right (gain n c) (msb n c.z-δ)
  unfold clipped carry
  split <;> omega

theorem regular (h:gain n c+δ≤msb n c.z) :
    clipped n δ c=units n c-δ := by
  unfold clipped units baseCost
  have e:min (gain n c) (msb n c.z-δ)=gain n c:=Nat.min_eq_left (by omega)
  rw [e]
  omega

theorem sound (hn:2≤n) (hd:δ≤1) (hi:2≤i) :
    clipped n δ (direct i)=units n (direct i)-δ ∧
    clipped n δ helper=units n helper-δ ∧
    clipped n δ (extend i)=units n (extend i)-δ := by
  refine ⟨regular ?_,regular ?_,regular ?_⟩
  · rw [(direct_price hn hi).2.2]
    change 0+δ≤msb n (M i)
    rw [prod hn hi];omega
  · rw [(seed_price hn).2.2]
    change 1+δ≤msb n 3
    rw [three hn];omega
  rw [(ext_price hn hi).2.2]
  change i+δ≤msb n (M (i+2))
  rw [prod hn (by omega:2≤i+2)];omega

theorem short_clipped (hn:2≤n) (hd:δ≤1) (ha:4≤a) (k:Nat) :
    total (clipped n δ) (short a k)=baseline a k n-δ*k := by
  have e:total (clipped n δ) (short a k)=total (units n) (short a k)-δ*k:=by
    induction k with
    | zero=>simp [total,short]
    | succ k ih=>
      rw [short,total_cons,total_cons,(sound hn hd (show 2≤a+2*k by omega)).1,ih,
        Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  rwa [short_cost hn ha] at e

theorem long_clipped (hn:2≤n) (hd:δ≤1) (ha:4≤a) (k:Nat) :
    total (clipped n δ) (long a k)=total (units n) (long a k)-(δ:Int)*(k+1) := by
  have u:=sound hn hd (show 2≤a by omega)
  induction k with
  | zero=>simp only [long,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,u.2.1];grind
  | succ k ih=>
    cases k with
    | zero=>simp only [long,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,u.1,u.2.1];grind
    | succ k=>
      rw [long,total_cons,total_cons,(sound hn hd (show 2≤a+2*k by omega)).2.2,ih]
      grind

theorem no_clip (hn:2≤n) (h:w≤n) (cl:Legal l) (b:Fits l w) :
    total (clipped n 0) l=total (units n) l := by
  induction cl with
  | base=>rfl
  | @step d t old _ my ok ih=>
    have g:=gain_bound hn h (b d List.mem_cons_self).2.1 (old.positive _ my)
    have lo:=monotone hn (Int.le_refl 1) (show 1≤d.z from ok.2.1)
    rw [one hn] at lo
    rw [total_cons,total_cons,ih b.tail,regular (by have:=(b d List.mem_cons_self).2.1;omega)]
    simp

#print axioms short_clipped
#print axioms long_clipped
#print axioms no_clip
#print axioms saturated
end WordBits
