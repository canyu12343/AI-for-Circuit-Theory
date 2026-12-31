import BcComplete
namespace WordBits
set_option maxHeartbeats 1600000
variable {a i j k n w:Nat} {l:Net} {x y:Int} {c:Cell}

theorem Legal.positive (h:Legal l) : ∀x∈1::labels l,1≤x := by
  induction h with
  | base=>
    intro x hx
    obtain rfl:=List.mem_singleton.mp hx
    exact Int.le_refl _
  | @step c t before _ _ ok ih=>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|z
    · exact Int.le_refl _
    rcases List.mem_cons.mp z with rfl|u
    · exact ok.2.1
    exact ih _ (List.mem_cons_of_mem _ u)

theorem monotone (hn:2≤n) (p:1≤x) (xy:x≤y) : msb n x≤msb n y := by
  have h:=large hn
  have lt:=Int.mul_le_mul_of_nonneg_left xy (show 0≤M n by omega)
  have pos:=Int.mul_le_mul_of_nonneg_left p (show 0≤M n by omega)
  unfold msb
  have eq:0<(M n*x).toNat:=by omega
  have le:=(Nat.log2_lt (k:=(M n*y).toNat.log2+1) (Nat.ne_of_gt eq)).mpr (by
    have:=Nat.lt_log2_self (n:=(M n*y).toNat)
    omega)
  omega

theorem gain_bound (hn:2≤n) (h:w≤n) (p:c.p≤w) (v:1≤c.y) : gain n c≤c.p := by
  have hi:=monotone hn (Int.le_refl 1) v
  rw [one hn] at hi
  unfold gain
  split <;> simp [show c.p≤msb n c.y by omega]

theorem unit_floor (hn:2≤n) (h:w≤n) (p:c.p≤w) (v:1≤c.y) :
    (msb n c.z:Int)-c.p≤units n c := by
  have lo:=gain_bound hn h p v
  unfold units baseCost carry
  split <;> omega

theorem unit_pos (hn:2≤n) (h:w≤n) (p:c.p≤w) (v:1≤c.y) (u:1≤c.z) :
    0≤units n c := by
  have l:=unit_floor hn h p v
  have m:=monotone hn (Int.le_refl 1) u
  rw [one hn] at m
  omega

def Pick (i:Nat) (z:Int) := ∃q:Int,q%2=1 ∧ z+1=2^i*q

theorem whole (i:Nat) : Pick i (M i) := ⟨1,by decide,by rw [M];omega⟩
theorem exclusive (a:Pick i x) (b:Pick j x) : i=j := by
  obtain ⟨u,h,e⟩:=a
  obtain ⟨v,t,f⟩:=b
  exact (odd_cancel h t (e.symm.trans f)).1

/-- Cheap over-shifting of a Mersenne target forces a distinct, higher output
    with the same valuation of z+1. -/
theorem related (x1:1≤c.x) (oc:c.ok) (sub:c.op=.minusL)
    (z:c.z=M i) (high:i<c.p) : Pick i c.y ∧ M i<c.y ∧ 2^c.p≤c.y := by
  have s:=Int.mul_le_mul_of_nonneg_left x1 (Int.le_of_lt (pos c.p))
  have r:c.r=0:=by rcases oc.1 with h|h <;> omega
  have e:=oc.2.2.2
  rw [r,z,Int.pow_zero,Int.one_mul] at e
  have eq:c.y=2^c.p*c.x+M i:=by
    rw [sub,Op.apply] at e;omega
  have p:=Int.mul_pos (pos c.p) (show 0<c.x by omega)
  have :=oc.2.1
  refine ⟨?_,by omega,by omega⟩
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show i+1≤c.p by omega)
  exact ⟨1+2*(2^d*c.x),by omega,by rw [eq,hd,M,Int.pow_add,Int.pow_succ];grind⟩

theorem cheap (hn:2≤n) (h:w≤n) (hi:2≤i) (x1:1≤c.x) (y1:1≤c.y)
    (oc:c.ok) (cap:c.p≤w) (z:c.z=M i) (lt:units n c≤n) :
    i<c.p ∧ c.op=.minusL := by
  have mz:msb n c.z=n+i:=by rw [z,prod hn hi]
  have le:=unit_floor hn h cap y1
  have pp:i≤c.p:=by omega
  have r:c.r=0:=by rcases oc.1 with e|e <;> omega
  have e:=oc.2.2.2
  rw [r,z,Int.pow_zero,Int.one_mul] at e
  have s:=Int.mul_le_mul_of_nonneg_left x1 (Int.le_of_lt (pos c.p))
  have tt:=up pp
  have sub:c.op=.minusL:=by
    cases eq:c.op with
    | plus=>rw [eq,Op.apply,M] at e;omega
    | minusR=>
      have g:gain n c=0:=by rw [gain,eq]
      unfold units baseCost carry at lt
      split at lt <;> omega
    | minusL=>rfl
  rw [sub,Op.apply] at e
  have p:=Int.mul_pos (pos c.p) (show 0<c.x by omega)
  have my:=monotone hn (x:=M i) (y:=c.y) (by have:=large hi;omega) (by omega)
  rw [prod hn hi] at my
  have g:gain n c=c.p:=by rw [gain,sub]
  unfold units baseCost carry at lt
  exact ⟨by split at lt <;> omega,sub⟩

#print axioms cheap
#print axioms related
end WordBits
