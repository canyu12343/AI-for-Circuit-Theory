import DtLedger

namespace Fixed.Two
open Ratios

/-- A bound depending only on width and the number of available charges.
    For j=min(k,2*w-3), sum the list w, w-1, w-1, w-2, w-2, ... up to j.
    The subtraction is exact. This concerns the charging bound only. -/
def envelope (w k : Nat) :=
  min k (2*w-3)*w-loss (min k (2*w-3))

variable {w n k c : Nat}

theorem loss_step (u : n≤k) (h : k≤2*w-3) (b : c+loss n≤n*w) :
    c+loss k≤k*w := by
  induction k with
  | zero =>
    rw [show n=0 by omega] at b
    exact b
  | succ k ih =>
    by_cases eq : n=k+1
    · rwa [eq] at b
    have a := ih (by omega) (by omega)
    rw [loss_succ,Nat.succ_mul]
    omega

theorem loss_le (h : k≤2*w-3) : loss k≤k*w := by
  have u := loss_step (c:=0) (n:=0) (Nat.zero_le _) h (by simp [loss])
  omega

theorem envelope_mono (h : n≤k) (w : Nat) : envelope w n≤envelope w k := by
  have u := loss_step (c:=envelope w n) (n:=min n (2*w-3)) (k:=min k (2*w-3))
    (w:=w) (by omega) (by omega) (by
      have := loss_le (w:=w) (k:=min n (2*w-3)) (by omega)
      unfold envelope
      omega)
  unfold envelope at u ⊢
  omega

theorem envelope_last (w : Nat) : envelope w (2*w-3)=w*w-2 := by
  cases w with
  | zero => decide
  | succ w =>
    cases w with
    | zero => decide
    | succ w =>
      have a : 2*(w+1+1)-3=2*w+1 := by omega
      have e : 2*w*(2*w)=4*(w*w) := by change 2*w*(2*w)=2*2*(w*w);ac_rfl
      have f : 2*w*w=2*(w*w) := Nat.mul_assoc _ _ _
      change envelope (w+1+1) _=(w+1+1)*(w+1+1)-2
      unfold envelope
      rw [a,Nat.min_self]
      simp only [loss,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,e,f]
      omega

theorem envelope_cap (w k : Nat) : envelope w k≤w*w-2 := by
  have a := envelope_mono (Nat.min_le_right k (2*w-3)) w
  rw [envelope_last] at a
  simpa [envelope,Nat.min_assoc] using a

theorem ranked_bound {l : List Int} (d : l.Nodup) (a : ∀ t∈l, Ask w t)
    (p : ∀ t∈l, 0<q w t) (u : l.length≤k) : charge w l≤envelope w k := by
  have v := seat_limit d a p
  have b := loss_step (k:=min k (2*w-3)) (by omega) (by omega) (charge_ranked d a p)
  unfold envelope
  omega

theorem upper_envelope {P : Plan} {ts : List Int} (ask : ∀ t∈ts, Ask w t)
    (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+envelope w P.capacity)) ts := by
  obtain ⟨A,r,c⟩ := h
  obtain ⟨X,a⟩ := r.normalize
  obtain ⟨E,u⟩ := reserve_all a r ask c
  obtain ⟨us,v⟩ := trim E ts
  have e : charge w us≤envelope w P.capacity := by
    apply ranked_bound v.clean (fun t m => ask _ (v.sub m)) _ (v.size a u)
    exact fun t m => Nat.lt_of_lt_of_le (v.active t m) (u _ (v.sub m)).pay
  exact (compress ask a u v).weaken (fun g => g.mono (Nat.add_le_add_left e _))

theorem upper_square {P : Plan} {ts : List Int} (w2 : 2≤w) (ask : ∀ t∈ts, Ask w t)
    (h : Feasible P Gate ts) : Feasible P (Safe (w*w+w)) ts := by
  have := Nat.mul_le_mul w2 w2
  have := envelope_cap w P.capacity
  exact (upper_envelope ask h).weaken (fun g => g.mono (by omega))

#print axioms envelope_last
#print axioms upper_envelope
#print axioms upper_square
end Fixed.Two
