import SevenRows
import MCScale
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

open Safe.Dyad
variable {F Z L t : Int}

def Link (x y : Int) := x=y ∨ Gate x 1 y

theorem Link.rev (e : Link x y) : Link y x := by
  rcases e with e|e
  · exact .inl e.symm
  exact .inr (gate_pivot e.swap)

theorem Link.use {T : List Int} {known : Int → Prop} {u v : Int}
    (e : Link x y) (cl : Closed T u v known) (root : known 1) (hx : known x)
    (allow : y∈T ∨ y=u ∨ y=v) : known y := by
  rcases e with e|e
  · exact e ▸ hx
  exact cl _ _ _ hx root allow e

theorem abs_odd {f F : Int} (sg : Signed f F) (o : IsOdd f) : IsOdd F := by
  rcases sg with e|e
  · exact e ▸ o
  rw [e] at o
  simpa only [Int.neg_neg] using o.neg

theorem gate_diff {X Y z : Int} (px : 0<X) (py : 0<Y) (sx : Signed x X) (sy : Signed y Y)
    (hp : 1≤p) (eq : x-y=2^p*z ∨ x-y= -(2^p*z)) (pz : 0<z) : Gate X Y z := by
  refine .inr (.inr ⟨p,hp,?_⟩)
  have := Int.mul_pos (positive p) pz
  unfold Signed at *
  omega

theorem link_shift {X Y : Int} (px : 0<X) (py : 0<Y) (sx : Signed x X) (sy : Signed y Y)
    (hp : 1≤p) (eq : x-y=2^p ∨ x-y= -(2^p)) : Link X Y := by
  have g := gate_diff px py sx sy hp (z:=1) (by rw [Int.mul_one];exact eq) (by decide)
  exact .inr (gate_pivot g).swap

theorem small_t (b : -2≤t ∧ t≤2) (nz : t≠0) : Single t := by
  rcases (show t=1 ∨ t= -1 ∨ t=2 ∨ t= -2 by omega) with e|e|e|e
  · exact ⟨0,.inl e⟩
  · exact ⟨0,.inr e⟩
  · exact ⟨1,.inl e⟩
  exact ⟨1,.inr e⟩

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem qOne (hh : 5≤h) : q=1 ∨ q= -1 := by
  have := z.hi
  have := up (show i≤1 by omega)
  have := z.qAbs
  obtain ⟨_,_⟩ := z.oddQ
  omega

theorem gSmall : Small M g := by
  have := z.gt
  have := z.big
  have := z.eg
  have := z.qSmall
  have := z.sa.2.1
  have := Int.mul_le_mul_of_nonneg_right (up z.tt) (show (0:Int)≤g by omega)
  refine ⟨by omega,?_,z.og⟩
  rcases z.sign with e|e <;> subst η <;> omega

theorem directA (hh : 5≤h) : Link a g := by
  have e := z.eg
  have := z.qOne hh
  have k : 2^τ*g=a+1 ∨ 2^τ*g=a-1 := by
    rcases z.sign with s|s <;> subst η <;> omega
  exact .inr (.inr (.inr ⟨τ,z.tt,by omega⟩))

theorem directB (hh : 5≤h) (sf : Signed f F) (pf : 0<F) : Link B F := by
  have s : Signed (-η*f) F := by
    unfold Signed at *
    rcases z.sign with e|e <;> subst η <;> omega
  apply link_shift z.sb.1 pf z.sb' s z.posU
  have v := z.eqQ
  rw [Int.neg_mul]
  rcases z.qOne hh with e|e <;> rw [e] at v <;> omega

theorem directC (sf : Signed f F) (pf : 0<F) : Gate B F C := by
  have eq := z.eqF
  have g := gate_diff z.sb.1 z.sc.1 z.sb' z.sc' z.pr (z:=F)
    (by rcases sf with e|e <;> rw [e] at eq <;> (try simp only [Int.mul_neg] at eq) <;> omega) pf
  exact (gate_pivot g).swap

theorem directD : Gate a g d := by
  have e := z.eqD.trans z.nraw
  apply Tri.gate (p:=r) (q:=τ) (r:=s-u) z.sa.2.2 z.og z.sd.2.2
  rw [e];unfold Tri
  rcases z.sign with v|v <;> subst η <;> omega

theorem directRow (hh : 5≤h) (sf : Signed f F) (pf : 0<F) (sz : Small M Z)
    (sl : Small M L) (row : Row w h i a f Z L t) : Link a Z ∧ Link F L := by
  obtain ⟨l,r',sign,n,eq⟩ := row
  by_cases nz : t=0
  · rw [nz,Int.add_zero] at eq
    rw [nz,Int.mul_zero,Int.sub_zero] at sign
    exact ⟨.inl (Isame z.sa.2.2 sz.2.2 sz.1 eq),.inl (unique_pos_sign pf sl.1 sf sign)⟩
  have kw : K h≤2 := up (show 6-h≤1 by omega)
  obtain ⟨m,pm⟩ := small_t (by omega : -2≤t ∧ t≤2) nz
  constructor
  · right
    apply Tri.gate (p:=6-h-i) (q:=m) (r:=n) z.sa.2.2 one_odd sz.2.2
    rw [Int.mul_one];unfold Tri;unfold D at eq
    omega
  · apply link_shift pf sl.1 sf sign (show 1≤w-(6-h)+m by have := z.hw;omega)
    rw [Int.pow_add]
    unfold W
    rcases pm with e|e <;> subst t <;> (try rw [Int.mul_neg]) <;> omega

theorem directPair (hh : 5≤h) (sf : Signed f F) (pf : 0<F)
    (sz : Small M x) (sl : Small M y) (gate : Gate x y J) :
    (Link a x ∧ Link F y) ∨ (Link a y ∧ Link F x) := by
  obtain ⟨t,ht|ht⟩ := z.coverage sz sl gate
  · exact .inl (z.directRow hh sf pf sz sl ht)
  exact .inr (z.directRow hh sf pf sl sz ht)

end Frame
#print axioms Frame.directPair
#print axioms Frame.directC
#print axioms Frame.directD
end Safe.Seven
