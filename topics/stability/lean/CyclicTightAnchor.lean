import QfLift
import CyclicTightPaths
import CyclicTightSlope

/-!
An odd value times 2^s forces a term at an exponent between s-L
and s, even if the expansion contains negative exponents or carries.
-/
namespace Breakpoint.Tight
open Gap RootThree
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

variable {I : Type} {L N : Nat} {s z : Int}

private theorem digit_above {f : Digits} {m n : Nat}
    (small : Prefix L f) (odd : IsOdd z)
    (eq : pref f n = 2^m*z) (lt : m < n) :
    ∃ j, j ≤ m ∧ m ≤ j+L ∧ f j ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have empty : ∀ j, j ≤ m → m ≤ j+L → f j = 0 :=
    fun j a b => Classical.byContradiction fun v => no ⟨j,a,b,v⟩
  have d : (2:Int)^m ∣ pref f m := by
    have e : (2:Int)^m ∣ pref f n := ⟨z,eq⟩
    have h := Int.dvd_sub e (tail (f:=f) (Nat.le_of_lt lt))
    rwa [show pref f n - (pref f n - pref f m) = pref f m by omega] at h
  have l := gap small (fun i hi => empty i (Nat.le_of_lt hi)) d
  have l' : pref f (m+1) = 0 := by
    rw [pref,l,empty m (by omega) (by omega)]
    simp
  have w := tail (f:=f) (show m+1 ≤ n from lt)
  rw [l',Int.sub_zero,eq,Int.pow_succ] at w
  obtain ⟨k,hk⟩ := w
  rw [Int.mul_assoc] at hk
  have p := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt
    (show (0:Int)<2^m from Int.pow_pos (by decide))) hk
  obtain ⟨u,hu⟩ := odd
  omega

theorem odd_near {w : List I} {a p : I → Int}
    (small : ∀ j, window L w a p j < 2^(L+1)) (odd : IsOdd z)
    (eq : evalPow w a p = tw s * (z:Rat)) :
    ∃ x∈w, p x ≤ s ∧ s ≤ p x + (L:Int) := by
  obtain ⟨t,ht⟩ := has_offset w p
  let o := max t (-s)
  have ho : ∀ i∈w, 0 ≤ o+p i := by
    intro i hi
    have := ht i hi
    unfold o
    omega
  let m := (o+s).toNat
  let e := fun i => (o+p i).toNat
  have om : 0 ≤ o+s := by unfold o; omega
  have eq' : total w (fun i => a i*2^(e i)) = 2^m*z := by
    rw [← Rat.intCast_inj,clear a p ho,eq,← Rat.mul_assoc,← tw_add,
        Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
    unfold m tw
    rw [← Rat.zpow_natCast,Int.toNat_of_nonneg om]
  obtain ⟨n,high⟩ := total_high w e
  have hi : ∀ i∈w, e i < n+m+1 := fun i h => by have := high i h; omega
  have lt : Prefix L (digit w a e) :=
    window_prefix (shifted_window ho small) (fun _ _ => Nat.le_refl _)
  obtain ⟨j,lj,hj,nz⟩ := digit_above lt odd ((recombine a e hi).trans eq') (by omega)
  obtain ⟨x,hx,wit,_⟩ := some_term nz
  have := ho x hx
  unfold e at wit
  unfold m at lj hj
  exact ⟨x,hx,by omega,by omega⟩

variable {r : List Nat} {u : Vec Nat} {a b d : Row} {B C h : Nat}

def Foot (r : List Nat) (N L : Nat) (u : Vec Nat) (s : Int) : Prop :=
  ∃ f c, (∀ j ∈ r, 0 ≤ f j ∧ f j ≤ 1) ∧
    lin r N u f c ≤ s ∧ s ≤ lin r N u f c + (L:Int)

def OddValue (x : Rat) := ∃ z : Int, IsOdd z ∧ x = (z:Rat)

private theorem sum_foot (nd : r.Nodup)
    (ha : Paths r N L u a h B) (hb : Paths r N L u b h C)
    (cap : B+C < 2^(L+1)) (x y : Mult) (odd : IsOdd z)
    (eq : x.rat 0 * val r N u a + y.rat 0 * val r N u b = tw s * (z:Rat)) :
    Foot r N L u s := by
  have p : ShiftAt r none := by intro i e; cases e
  let w := bumpRow a x none ++ bumpRow b y none
  have wide : Wide1 w := (ha.raw.wide x).append (hb.raw.wide y)
  have light : ∀ j,window L w Slot.a (index r N 0 u) j < 2^(L+1) := by
    intro j
    unfold w
    rw [window_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (ha.charge _ p nd 0 _)
      (hb.charge _ p nd 0 _)) cap
  have ev : evalPow w Slot.a (index r N 0 u) = tw s * (z:Rat) := by
    unfold w
    rw [evalPow_append,ha.raw.shift_eval _ p nd,hb.raw.shift_eval _ p nd]
    exact eq
  obtain ⟨i,hi,lo,up⟩ := odd_near light odd ev
  simp only [index,affine,Int.mul_zero,Int.add_zero] at lo up
  exact ⟨i.d,i.c,fun j _ => (wide _ hi).2.2 j,lo,up⟩

private theorem sign_odd (x : Mult) (h : IsOdd z) : IsOdd (x.sign*z) := by
  rcases x.unit with a|a
  · rw [a,Int.one_mul]
    exact h
  rw [a,Int.neg_one_mul]
  exact h.neg

private theorem left_foot (nd : r.Nodup)
    (hb : Paths r N L u b h B) (hd : Paths r N L u d h C)
    (cap : B+C < 2^(L+1)) (x y : Mult) (hx : x.b=1) (hy : y.b=0)
    (oa : OddValue (val r N u a))
    (eq : x.rat s * val r N u a + y.rat s * val r N u b = val r N u d) :
    Foot r N L u s := by
  obtain ⟨z,odd,ev⟩ := oa
  apply sum_foot nd hb hd cap y minus (sign_odd x odd).neg
  rw [ev] at eq
  rw [Rat.intCast_neg,Rat.intCast_mul]
  have m : minus.rat 0 = -1 := by simp [Mult.rat,minus]
  rw [m]
  simp only [Mult.rat,hx,hy,Int.zero_mul,Int.one_mul,tw_zero,Rat.mul_one] at eq ⊢
  grind only

/-- At a genuine output the three odd labels guarantee a one-sided
    estimate for either the private shift or its negative. -/
theorem gate_foot (nd : r.Nodup)
    (ha : Paths r N L u a h B) (hb : Paths r N L u b h B)
    (hd : Paths r N L u d h C) (cap : B+B+C < 2^(L+1)) (x y : Mult)
    (oa : OddValue (val r N u a)) (ob : OddValue (val r N u b))
    (od : OddValue (val r N u d))
    (eq : x.rat s * val r N u a + y.rat s * val r N u b = val r N u d) :
    Foot r N L u s ∨ Foot r N L u (-s) := by
  rcases x.bit with hx|hx <;> rcases y.bit with hy|hy
  · obtain ⟨i,ui,ei⟩ := oa
    obtain ⟨j,uj,ej⟩ := ob
    obtain ⟨k,uk,ek⟩ := od
    have w : x.sign*i + y.sign*j = k := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul]
      simpa [ei,ej,ek,Mult.rat,hx,hy] using eq
    obtain ⟨t,et⟩ := sign_odd x ui
    obtain ⟨v,ev⟩ := sign_odd y uj
    obtain ⟨r,er⟩ := uk
    omega
  · rw [Rat.add_comm] at eq
    exact .inl (left_foot nd ha hd (by omega) y x hy hx ob eq)
  · exact .inl (left_foot nd hb hd (by omega) x y hx hy oa eq)
  right
  obtain ⟨z,odd,ev⟩ := od
  apply sum_foot nd ha hb (by omega) x y odd
  rw [← ev,← eq]
  have p : tw (-s)*tw s = 1 := by rw [← tw_add,show -s + s = 0 by omega,tw_zero]
  simp only [Mult.rat,hx,hy,Int.one_mul,tw_zero,Rat.mul_one]
  grind only

end Breakpoint.Tight
