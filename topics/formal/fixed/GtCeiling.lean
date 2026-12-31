import GtFrontier

namespace Fixed.Tri.Sweep
open Build
variable {m t n : Nat}

def lastPanel (m : Nat) := 4*m+14
def peak (m : Nat) := z m (lastPanel m) 5
def span (m : Nat) := peak m-z m (lastPanel m) 4

theorem last_bound (m : Nat) : lastPanel m<4*m+15 := by unfold lastPanel;omega

theorem sizes (m : Nat) :
    648*start m+4*(lastPanel m)*Q=span m ∧
    972*start m+24*(lastPanel m)*Q=peak m ∧
    z m (lastPanel m) 4<span m ∧ span m<peak m ∧
    512*start m<span m ∧ peak m<973*start m := by
  simp only [span,peak,z,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,start,B,Q,lastPanel]
  omega

theorem narrow (m : Nat) : span m+7<peak m := by
  simp only [span,peak,z,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,start,B,Q,lastPanel]
  omega

theorem lower_range (m : Nat) : start m+B m+c+10<span m ∧ 3≤span m := by
  have b := (sizes m).2.2.2.2.1
  unfold start B Q at b
  unfold start B c Q
  omega

theorem greatest (ht : t<4*m+15) : z m t 5≤peak m ∧ z m t 4<span m ∧
    z m t 5-z m t 4≤span m := by
  simp only [span,peak,z,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,start,B,Q,lastPanel]
  omega

theorem before (u : n∈cal m (lastPanel m)) :
    n=peak m ∨ n≤z m (lastPanel m) 4 := by
  let t:=lastPanel m
  have a : p m t≤start m := seed_le (op_range (last_bound _))
  have b : start m<z m t 0 := by
    have := start_pos m
    simp only [z,Nat.pow_zero,Nat.one_mul]
    omega
  have c0 : z m t 0<z m t 1 := z_step _ _ 0
  have d0 : z m t 1<z m t 2 := z_step _ _ 1
  have e0 : z m t 2<z m t 3 := z_step _ _ 2
  have f0 : z m t 3<z m t 4 := z_step _ _ 3
  change n∈cal m t at u
  change n=z m t 5 ∨ n≤z m t 4
  simp only [cal,List.mem_cons,List.not_mem_nil,or_false] at u
  omega

def lowerBits (m t : Nat) :=
  [0,p m t,z m t 0,z m t 1,z m t 2,z m t 3,z m t 4]

theorem apart (ht : t<4*m+15) : ∀ n∈lowerBits m t,n<peak m-7 := by
  have a : p m t≤start m := seed_le (op_range ht)
  have b : start m<z m t 0 := by
    have := start_pos m
    simp only [z,Nat.pow_zero,Nat.one_mul]
    omega
  have c0 : z m t 0<z m t 1 := z_step _ _ 0
  have d0 : z m t 1<z m t 2 := z_step _ _ 1
  have e0 : z m t 2<z m t 3 := z_step _ _ 2
  have f0 : z m t 3<z m t 4 := z_step _ _ 3
  have g0 := (greatest ht).2.1
  have q := narrow m
  have top : z m t 4<peak m-7 := by omega
  clear q g0 ht
  simp only [lowerBits,List.forall_mem_cons,List.not_mem_nil]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,top,fun _ e => e.elim⟩

theorem cap_split (m t : Nat) :
    C m t=binary (lowerBits m t)+2^(z m t 5) := by
  simp only [C,cal,lowerBits,binary_cons,binary_nil,Int.add_zero,Int.add_assoc]

theorem cap_fits (ht : t<4*m+15) : Fits (peak m+1) (C m t) := by
  have f : Fits (peak m-7+7) (binary (lowerBits m t)) := binary_range (apart ht)
  have u : Fits (peak m) (binary (lowerBits m t)) := f.widen (by
    have := (sizes m).2.1
    have := start_pos m
    omega)
  have b := Nat.pow_le_pow_right (n:=2) (by decide) (greatest ht).1
  have v0 : (↑((2:Nat)^z m t 5):Int) = 2^z m t 5 := Int.natCast_pow 2 _
  have q : (↑((2:Nat)^peak m):Int) = 2^peak m := Int.natCast_pow 2 _
  have p := (C_odd m t).1.pos
  unfold Fits at u ⊢
  rw [Nat.pow_succ]
  have v:=cap_split m t
  omega

theorem primary_size {w : Nat} (q : (C m (lastPanel m)).natAbs<2^w) : peak m<w := by
  let t:=lastPanel m
  have a : C m t=binary (lowerBits m t)+2^peak m := cap_split _ _
  have p : (↑((2:Nat)^peak m):Int) = 2^peak m := Int.natCast_pow 2 _
  have b := binary_nonneg (lowerBits m t)
  change (C m t).natAbs<2^w at q
  have v : (2:Nat)^peak m<2^w := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v

#print axioms cap_fits
#print axioms primary_size
end Fixed.Tri.Sweep
