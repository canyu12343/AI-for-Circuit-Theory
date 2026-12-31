import SevenFrame
namespace Safe.Seven
open Gap Safe.Dual

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

variable {v : Nat} {l zt t : Int}

theorem input_min {z l : Int} (sm : Small M z) (sl : Small M l) (mj : M≤J)
    (g : Sc z l J) : Input J z l := by
  obtain ⟨p,hp,e⟩ := g
  have := Int.mul_pos (positive p) sm.1
  have := sl.2.1
  rcases e with u|u|u
  · exact ⟨p,hp,-l,.inr rfl,by omega⟩
  · omega
  exact ⟨p,hp,l,.inl rfl,by omega⟩

theorem inputs_min {z l : Int} (sm : Small M z) (sl : Small M l) (mj : M≤J)
    (g : Gate z l J) : Input J z l ∨ Input J l z := by
  rcases g with u|u|⟨p,hp,e⟩
  · exact .inl (input_min sm sl mj u)
  · exact .inr (input_min sl sm mj u)
  have := Int.mul_le_mul_of_nonneg_right (up hp)
    (show 0≤J by have := sm.1;have := sm.2.1;omega)
  unfold Small at *
  omega

theorem odd_doubled {x y : Int} (ox : IsOdd x) (ey : x=2*y) : False := by
  obtain ⟨u,h⟩ := ox
  omega

theorem unique_pos_sign (px : 0<x) (py : 0<y) (s1 : Signed l x)
    (s2 : Signed l y) : x=y := by unfold Signed at *;omega

theorem sign_odd {x : Int} (ox : IsOdd x) : Signed x (x.natAbs:Int) := by
  unfold Signed
  obtain ⟨_,_⟩ := ox
  omega

def Row (w h i : Nat) (a f Z L t : Int) : Prop :=
  -K h≤t ∧ t≤K h ∧
  Signed (f-W w h*t) L ∧ ∃ n : Nat, D h i*a+t=2^n*Z

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem gBound (small:h≤4) : g<2^h := by
  have hp := positive h
  have ht := z.hlo
  have hi := z.hi
  have hr : (32:Int)≤2^r := up (show 5≤r by have:=z.hh;have:=z.hw;omega)
  have lim := up small
  have hm := pow_prod (show r+h=w by have := z.hh;omega)
  rw [←z.base] at hm
  apply Classical.byContradiction;intro no
  have ne : (2:Int)^h≠g := by
    intro e
    have dh := pair_half (show 1≤h by omega)
    rw [e] at dh
    exact odd_doubled z.og dh
  have nb : 2^h+1≤g := by omega
  rcases Nat.lt_or_ge τ r with lt|ge
  · have rg : (2:Int)^(r-τ)≤2*D h i := by
      have tj := z.tj
      have hh := z.hh
      rw [show 2*D h i=(2:Int)^(1+(6-h-i)) from pow_prod (m:=1) (n:=6-h-i) rfl]
      exact up (by omega)
    have nq : -2*K h≤2^(r-τ)*q ∧ 2^(r-τ)*q≤2*K h := by
      have t := abs_mult z.qAbs (Int.le_of_lt (positive (r-τ))) rfl
      have u := Int.mul_le_mul_of_nonneg_right rg (Int.le_of_lt (positive i))
      rw [Int.mul_assoc,z.eqR] at u
      have := z.kw
      omega
    have safe : (2:Int)^h+1+2*K h≤2^r := by
      by_cases h4:h=4
      · subst h
        unfold K;omega
      have : (64:Int)≤2^r:=up (show 6≤r by have:=z.hh;have:=z.hw;omega)
      have := z.kw
      omega
    have eq : d=(2^r+η)*g-η*(2^(r-τ)*q) := by
      have e := z.eg
      have pe := pow_prod (show r-τ+τ=r by omega)
      rw [z.divided lt,show a=2^τ*g-η*q by omega,Int.mul_sub,←Int.mul_assoc,pe]
      grind
    have bound := Int.mul_le_mul_of_nonneg_left nb (show 0≤2^r+η by have := z.sign;omega)
    rw [Int.mul_add,Int.add_mul,hm,Int.mul_one] at bound
    have := z.sd.2.1
    rcases z.sign with e|e <;> subst η <;> omega
  · have u := Int.mul_le_mul_of_nonneg_left nb (Int.le_of_lt (positive r))
    have v := Int.mul_le_mul_of_nonneg_right (up ge) (show 0≤g by omega)
    rw [Int.mul_add,hm,Int.mul_one] at u
    have := z.eg
    have := z.sa.2.1
    have := z.qSmall
    rcases z.sign with e|e <;> subst η <;> omega

theorem Wbig : 4*2^(h+1)≤W w h := by
  have := z.hw
  have := z.hlo
  have := z.hi
  rw [show (4:Int)*2^(h+1)=2^(2+(h+1)) from pow_prod (m:=2) rfl]
  exact up (show 2+(h+1)≤w-(6-h) by omega)

theorem fSmall : -128<f ∧ f<128 := by
  have := z.hi
  have := up (show h+1≤7 by omega)
  have := z.fAbs
  omega

theorem Jexpr : J=W w h*(D h i*a)+f := by rw [←Int.mul_assoc,z.eqU,z.eqJ]

theorem shift (sz : Small M zt) (ll : l<M) (e : J=2^v*zt+l) :
    w-(6-h)≤v := by
  apply Classical.byContradiction;intro no
  have lw : 2*2^v≤W w h := by
    rw [Int.mul_comm,←Int.pow_succ]
    exact up (show v+1≤w-(6-h) by omega)
  have m := z.big
  have k := z.Wbig
  have := positive (h+1)
  have le : 2*(2^v*zt)≤W w h*M-W w h := by
    have lz := sz.2.1
    have u := Int.mul_le_mul_of_nonneg_left (by omega : zt≤M-1) (show 0≤W w h by omega)
    have l := Int.mul_le_mul_of_nonneg_right lw (Int.le_of_lt sz.1)
    rw [Int.mul_sub,Int.mul_one] at u
    rw [Int.mul_assoc] at l
    omega
  have ge : W w h*M+2*M≤2*(W w h*(D h i*a)) := by
    have l := Int.mul_le_mul_of_nonneg_left z.gap (show 0≤W w h by omega)
    rw [Int.mul_add,z.eqW] at l
    have wm : W w h*M=2*(W w h*2^(w-1)) := by rw [z.wHalf];grind
    omega
  have := z.Jexpr
  have := z.fAbs
  omega

theorem rows (sz : Small M x) (sy : Small M y) (ip : Input J x y) :
    ∃ t, Row w h i a f x y t := by
  obtain ⟨v,hv,l,sl,e⟩ := ip
  have b := sl.bounds sy
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (z.shift sz b.2 e)
  let t := 2^n*x-D h i*a
  have val : D h i*a+t=2^n*x := by unfold t;omega
  have k : f-W w h*t=l := by
    rw [hn,Int.pow_add,Int.mul_assoc,←val] at e
    change J=W w h*(D h i*a+t)+l at e
    rw [Int.mul_add] at e
    have := z.Jexpr
    omega
  have emp : -(W w h*(K h+1))<W w h*t ∧ W w h*t<W w h*(K h+1) := by
    rw [Int.mul_add,z.eqW,Int.mul_one]
    have := z.fAbs
    have := z.Wbig
    omega
  have := pmul_abs (r:=w-(6-h)) (y:=K h+1) (x:=t) emp
  exact ⟨t,by omega,by omega,k.symm ▸ sl,n,val⟩

theorem coverage (sz : Small M x) (sy : Small M y) (gate : Gate x y J) :
    ∃ t, Row w h i a f x y t ∨ Row w h i a f y x t := by
  rcases inputs_min sz sy z.mid gate with l|r
  · obtain ⟨t,k⟩ := z.rows sz sy l
    exact ⟨t,.inl k⟩
  obtain ⟨t,k⟩ := z.rows sy sz r
  exact ⟨t,.inr k⟩

theorem rowGate (row : Row w h i a f x y t) : Gate x y J := by
  obtain ⟨_,_,sign,n,eq⟩ := row
  have := z.hw
  apply lift_gate (show 1≤w-(6-h)+n by omega)
  rw [Int.pow_add,Int.mul_assoc,←eq,z.Jexpr]
  change W w h*(D h i*a)+f=W w h*(D h i*a+t)+y ∨
    W w h*(D h i*a)+f=W w h*(D h i*a+t)-y
  rw [Int.mul_add]
  unfold Signed at sign
  omega

end Frame
#print axioms Frame.gBound
#print axioms Frame.coverage
#print axioms Frame.rowGate
end Safe.Seven
