import DualRules
namespace Safe.Dual
open Gap

variable {w p r : Nat} {a b c d e f h x y J H M u v : Int}

structure Scene (M J H : Int) : Prop where
  big : 8≤M
  middle : M≤J
  above : J<H
  high : M*M*M≤H
  midodd : IsOdd J
  topodd : IsOdd H

theorem positive (p : Nat) : (0:Int)<2^p := Int.pow_pos (by decide)
theorem up {p q:Nat} (le : p≤q) : (2:Int)^p≤2^q := by
  rcases Nat.eq_or_lt_of_le le with h|h
  · rw [h]; exact Int.le_refl _
  exact Int.le_of_lt (Int.pow_lt_pow_of_lt (by decide) h)

theorem large_sq (big : 8≤M) : 8*M≤M*M := by
  exact Int.mul_le_mul_of_nonneg_right big (by omega)
theorem Scene.cube (z : Scene M J H) : 8*(M*M)≤H := by
  have b := z.big
  have : 0 ≤ M*M := by have := large_sq b;omega
  have y := Int.mul_le_mul_of_nonneg_left b this
  have := z.high
  rw [Int.mul_comm] at y
  omega
theorem Scene.sq (z : Scene M J H) : M*M≤H := by
  have := z.cube
  have := z.big
  have := large_sq z.big
  omega

def Signed (u b:Int) := u=b ∨ u= -b
def Input (H a b:Int) := ∃ p : Nat, 1≤p ∧ ∃ u, Signed u b ∧ H=2^p*a+u
def Plus (H J d:Int) := ∃ s : Nat, 1≤s ∧ H+J=2^s*d
def Minus (H J d:Int) := ∃ s : Nat, 1≤s ∧ H-J=2^s*d
def Mix (H J d:Int) := Plus H J d ∨ Minus H J d

theorem gate_pivot (g : Gate a b H) : Gate H a b := by
  rcases g with g|g|g
  · exact .inr (.inl g.swap)
  · exact .inr (.inr g.swap)
  · exact .inl g

theorem cross (z : Scene M J H) (sm : Small M c) (g : Gate H J c) :
    Input H J c ∨ Mix H J c := by
  have mj := z.middle
  have jh := z.above
  have ⟨pc,lc,_⟩ := sm
  rcases g with ⟨p,hp,eq⟩|⟨p,hp,eq⟩|⟨p,hp,eq⟩
  · have := Int.mul_le_mul_of_nonneg_right (up hp) (by omega : 0≤H)
    omega
  · have := Int.mul_pos (positive p) (by omega : 0<J)
    left
    rcases eq with e|e|e
    · exact ⟨p,hp,-c,.inr rfl,by omega⟩
    · exact ⟨p,hp,c,.inl rfl,by omega⟩
    · omega
  · have := Int.mul_pos (positive p) pc
    right
    rcases eq with e|e|e
    · exact .inl ⟨p,hp,e.symm⟩
    · exact .inr ⟨p,hp,e.symm⟩
    · omega

theorem sr_input (big : 8≤M) (hi : M*M≤H) (sa : Small M a) (sb : Small M b)
    (g : Sc a b H) : Input H a b := by
  obtain ⟨p,hp,eq⟩ := g
  have := Int.mul_pos (positive p) sa.1
  have := sb.2.1
  have := large_sq big
  rcases eq with e|e|e
  · exact ⟨p,hp,-b,.inr rfl,by omega⟩
  · omega
  · exact ⟨p,hp,b,.inl rfl,by omega⟩

theorem incident (big : 8≤M) (hi : M*M≤H) (sa : Small M a) (sb : Small M b)
    (g : Gate a b H) : Input H a b ∨ Input H b a := by
  rcases g with g|g|⟨p,hp,eq⟩
  · exact .inl (sr_input big hi sa sb g)
  · exact .inr (sr_input big hi sb sa g)
  · have := large_sq big
    have := Int.mul_le_mul_of_nonneg_right (up hp) (by omega : 0≤H)
    unfold Small at *
    omega

theorem Signed.bounds (s : Signed u b) (sm : Small M b) : -M<u ∧ u<M := by
  unfold Signed at s;unfold Small at sm;omega

theorem p_high (hi : M*M≤H) (sa : Small M a) (hb : b<M)
    (eq : H=2^p*a+b) : M<2^p := by
  rcases (show M<2^p ∨ 2^p≤M by omega) with h|h
  · exact h
  have k := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt sa.1)
  have := sa.2.1
  have := sa.1
  have k' := Int.mul_le_mul_of_nonneg_left (by omega : a≤M-1) (by omega : 0≤M)
  rw [Int.mul_sub,Int.mul_one] at k'
  omega

theorem p_higher (hi : M*M*M≤H) (sa : Small M a) (hb : b<M)
    (eq : H=2^p*a+b) : M*M<2^p := by
  rcases (show M*M<2^p ∨ 2^p≤M*M by omega) with h|h
  · exact h
  have k := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt sa.1)
  obtain ⟨pa,la,_⟩ := sa
  have sq := Int.mul_le_mul_of_nonneg_right (by omega : (1:Int)≤M) (by omega : 0≤M)
  have k' := Int.mul_le_mul_of_nonneg_left (by omega : a≤M-1) (by omega : 0≤M*M)
  rw [Int.mul_sub,Int.mul_one] at k'
  omega

theorem scale_gap (hp : (2:Int)^w<2^p) : w<p := by
  rcases Nat.lt_or_ge w p with h|h
  · exact h
  have := up h
  omega

theorem low_equal (base : M=2^w) (hp : M<2^p) (hr : M<2^r)
    (u1 : -M<u) (u2 : u<M) (v1 : -M<v) (v2 : v<M)
    (eq : 2^p*a+u=2^r*b+v) : u=v := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show w+1≤p from scale_gap (base ▸ hp))
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show w+1≤r from scale_gap (base ▸ hr))
  rw [hk,hl,Int.pow_add,Int.pow_add,Int.pow_succ,← base] at eq
  have k' : (2*M)*(2^k*a-2^l*b)=v-u := by grind
  rcases Int.lt_trichotomy (2^k*a-2^l*b) 0 with lt|zero|gt
  · have h := Int.mul_le_mul_of_nonneg_left (by omega : 2^k*a-2^l*b≤-1) (by omega : 0≤2*M)
    omega
  · rw [zero,Int.mul_zero] at k';omega
  · have h := Int.mul_le_mul_of_nonneg_left (by omega : 1≤2^k*a-2^l*b) (by omega : 0≤2*M)
    omega

theorem core_eq (sa : Small M a) (sb : Small M b) (eq : 2^p*a=2^r*b) : a=b := by
  have ta := fact (Int.mul_pos (positive p) sa.1) sa.2.2 rfl
  have tb := fact (Int.mul_pos (positive p) sa.1) sb.2.2 eq
  exact ta.2.symm.trans tb.2

theorem input_unique (base : M=2^w) (hi : M*M≤H)
    (sa : Small M a) (sb : Small M b) (sc : Small M c) (sd : Small M d)
    (g : Input H a b) (g' : Input H c d) : a=c ∧ b=d := by
  obtain ⟨p,_,u,su,eq⟩ := g
  obtain ⟨r,_,v,sv,eq'⟩ := g'
  obtain ⟨u1,u2⟩ := su.bounds sb
  obtain ⟨v1,v2⟩ := sv.bounds sd
  have h := low_equal base (p_high hi sa u2 eq) (p_high hi sc v2 eq') u1 u2 v1 v2
    (eq.symm.trans eq')
  have eqac := core_eq sa sc (show 2^p*a=2^r*c by omega)
  have := sb.1
  have := sd.1
  unfold Signed at *
  omega

theorem anchor_unique (base : M=2^w) (big : 8≤M) (hi : M*M≤H)
    (sa : Small M a) (sb : Small M b) (sc : Small M c) (sd : Small M d)
    (g : Gate a b H) (g' : Gate c d H) : Same a b c d := by
  rcases incident big hi sa sb g with x|x <;> rcases incident big hi sc sd g' with y|y
  · exact .inl (input_unique base hi sa sb sc sd x y)
  · have z := input_unique base hi sa sb sd sc x y
    exact .inr z
  · have z := input_unique base hi sb sa sc sd x y
    exact .inr ⟨z.2,z.1⟩
  · have z := input_unique base hi sb sa sd sc x y
    exact .inl ⟨z.2,z.1⟩
end Safe.Dual
