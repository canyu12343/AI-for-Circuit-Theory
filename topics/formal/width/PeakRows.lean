import PeakFrame
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

open Safe.Dyad
variable {v : Nat} {l zt t F Z L : Int}
variable {T basis : List Int} {forced : List Event} {known : Int → Prop}
  {prior used : Int → Int → Prop}

def Row (w h i : Nat) (a f Z L t : Int) : Prop :=
  -K h≤t ∧ t≤K h ∧
  Signed (f-W w h*t) L ∧ ∃ n : Nat, D h i*a+t=2^n*Z

namespace Frame
variable (z : Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem Wbig : 512≤W w h := by
  have := z.hw
  have := z.hlo
  exact up (show 9≤w-(7-h) by omega)

theorem fSmall : -256<f ∧ f<256 := by
  have := z.hi
  have := up (show h+1≤8 by omega)
  have := z.fAbs
  omega

theorem Jexpr : J=W w h*(D h i*a)+f := by rw [←Int.mul_assoc,z.eqU,z.eqJ]

theorem shift (sz : Small M zt) (ll : l<M) (e : J=2^v*zt+l) :
    w-(7-h)≤v := by
  apply Classical.byContradiction;intro no
  have lw : 2*2^v≤W w h := by
    rw [Int.mul_comm,←Int.pow_succ]
    exact up (show v+1≤w-(7-h) by omega)
  have m := z.big
  have k := z.Wbig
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
  have := z.fSmall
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
    have := z.fSmall
    have := z.Wbig
    omega
  have := pmul_abs (r:=w-(7-h)) (y:=K h+1) (x:=t) emp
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
  apply lift_gate (show 1≤w-(7-h)+n by omega)
  rw [Int.pow_add,Int.mul_assoc,←eq,z.Jexpr]
  change W w h*(D h i*a)+f=W w h*(D h i*a+t)+y ∨
    W w h*(D h i*a)+f=W w h*(D h i*a+t)-y
  rw [Int.mul_add]
  unfold Signed at sign
  omega


theorem qOne (hh : 6≤h) : q=1 ∨ q= -1 := by
  have := z.hi
  have := up (show i≤1 by omega)
  have := z.qAbs
  obtain ⟨_,_⟩ := z.oddQ
  omega

theorem directA (hh : 6≤h) : Link a g := by
  have e := z.eg
  have := z.qOne hh
  have k : 2^τ*g=a+1 ∨ 2^τ*g=a-1 := by
    rcases z.sign with s|s <;> subst η <;> omega
  exact .inr (.inr (.inr ⟨τ,z.tt,by omega⟩))

theorem directB (hh : 6≤h) (sf : Signed f F) (pf : 0<F) : Link B F := by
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

theorem directRow (hh : 6≤h) (sf : Signed f F) (pf : 0<F) (sz : Small M Z)
    (sl : Small M L) (row : Row w h i a f Z L t) : Link a Z ∧ Link F L := by
  obtain ⟨l,r',sign,n,eq⟩ := row
  by_cases nz : t=0
  · rw [nz,Int.add_zero] at eq
    rw [nz,Int.mul_zero,Int.sub_zero] at sign
    exact ⟨.inl (Isame z.sa.2.2 sz.2.2 sz.1 eq),.inl (unique_pos_sign pf sl.1 sf sign)⟩
  have kw : K h≤2 := up (show 7-h≤1 by omega)
  obtain ⟨m,pm⟩ := small_t (by omega : -2≤t ∧ t≤2) nz
  constructor
  · right
    apply Tri.gate (p:=7-h-i) (q:=m) (r:=n) z.sa.2.2 one_odd sz.2.2
    rw [Int.mul_one];unfold Tri;unfold D at eq
    omega
  · apply link_shift pf sl.1 sf sign (show 1≤w-(7-h)+m by have := z.hw;omega)
    rw [Int.pow_add]
    unfold W
    rcases pm with e|e <;> subst t <;> (try rw [Int.mul_neg]) <;> omega

theorem directPair (hh : 6≤h) (sf : Signed f F) (pf : 0<F)
    (sz : Small M x) (sl : Small M y) (gate : Gate x y J) :
    (Link a x ∧ Link F y) ∨ (Link a y ∧ Link F x) := by
  obtain ⟨t,ht|ht⟩ := z.coverage sz sl gate
  · exact .inl (z.directRow hh sf pf sz sl ht)
  exact .inr (z.directRow hh sf pf sl sz ht)


theorem starting (hh : 6≤h) (sf : Signed f F) (pf : 0<F)
    (sT : ∀ x∈T, Small M x) (ha : a∈T)
    (lay : Layout J a B C d basis forced)
    (hist : History J T basis forced prior used) (root : known 1) (init : ∀ x∈basis, known x)
    (cl : Closed T F g known) : known a ∧ known F := by
  have known_ab : known a → known B → known a ∧ known F := by
    intro ka kb
    exact ⟨ka,(z.directB hh sf pf).use cl root kb (.inr (.inl rfl))⟩
  rcases lay with ⟨b1,_⟩|⟨b1,_⟩|⟨x,y,b1,gate,_⟩
  · exact known_ab (init _ (by simp [b1])) (init _ (by simp [b1]))
  · exact known_ab (init _ (by simp [b1])) (init _ (by simp [b1]))
  have mx : x∈basis := by simp [b1]
  have my : y∈basis := by simp [b1]
  rcases z.directPair hh sf pf (sT _ (hist.start x mx)) (sT _ (hist.start y my)) gate with
      ⟨lx,ly⟩|⟨ly,lx⟩
  · exact ⟨lx.rev.use cl root (init _ mx) (.inl ha),
      ly.rev.use cl root (init _ my) (.inr (.inl rfl))⟩
  exact ⟨ly.rev.use cl root (init _ my) (.inl ha),
      lx.rev.use cl root (init _ mx) (.inr (.inl rfl))⟩

theorem wide (hh : 6≤h) : Handles M J H a B C d := by
  intro T sT _ ha hb hc hd basis forced prior used lay hist
  let F := (f.natAbs:Int)
  have sf := sign_odd z.oddF
  have pf : 0<F := by have := z.fNon;unfold F;omega
  have hf : Small M F := ⟨pf,by have := z.smallF; unfold F;omega,abs_odd sf z.oddF⟩
  have mh := Int.le_of_lt (Int.lt_of_le_of_lt z.mid z.top)
  refine ⟨F,g,sm_increase _ hf mh,sm_increase _ z.gSmall mh,?_⟩
  intro known root init cl y goal _
  obtain ⟨ka,kf⟩ := z.starting hh sf pf sT ha lay hist root init cl
  have kb := (z.directB hh sf pf).rev.use cl root kf (.inl hb)
  have kg := (z.directA hh).use cl root ka (.inr (.inr rfl))
  have kc := cl _ _ _ kb kf (.inl hc) (z.directC sf pf)
  have kd := cl _ _ _ ka kg (.inl hd) z.directD
  rcases goal with fixed|⟨x,extra⟩
  · have t := Forced_k lay fixed
    simp at t
    rcases t with e|e|e|e <;> subst y <;> assumption
  obtain ⟨mx,my,_,gate,_⟩ := hist.extra _ _ extra
  rcases z.directPair hh sf pf (sT _ mx) (sT _ my) gate with ⟨_,ly⟩|⟨ly,_⟩
  · exact ly.use cl root kf (.inl my)
  exact ly.use cl root ka (.inl my)


end Frame
#print axioms Frame.wide
#print axioms Frame.coverage
#print axioms Frame.rowGate
end Safe.Peak
