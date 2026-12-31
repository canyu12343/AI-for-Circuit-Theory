import FcScale
namespace FanIn

variable {g b a n k m w p q : Nat}

theorem combine {V Q U e : Nat} (hv : 0 < V) (cost : V*e ≤ V*Q+a*m+U)
    (tabs : q*w*(V*Q) ≤ q*b*m) (border : q*w*U ≤ q*b*m)
    (scale : 2*(q*b)+q*a*w ≤ p*V) :
    q*w*e ≤ p*m := by
  have h := Nat.mul_le_mul_left (q*w) cost
  have h' := Nat.mul_le_mul_right m scale
  rw [Nat.mul_add,Nat.mul_add,show q*w*(a*m)=q*a*w*m by ac_rfl,
    show q*w*(V*e)=V*(q*w*e) by ac_rfl] at h
  rw [Nat.add_mul, Nat.mul_assoc 2,show p*V*m=V*(p*m) by ac_rfl] at h'
  apply Nat.le_of_mul_le_mul_left _ hv
  omega

/-- Integer-only asymptotic upper bound. If q*a < p*b and g^b ≤
    g^a*(g-1)^b, every target below g^(m+1) has a strict chain of
    length c with (c-m) ≤ (p/q)*m/w whenever g^w ≤ m and w is large.
    In particular take w=floor(log_g m). -/
theorem rate (hg : 3 ≤ g) (slope : Slope g a b) (fit : q*a < p*b)
    (big : cutoff (reserve a b p q) ≤ w) (mw : g^w ≤ m)
    (hn : 0 < n) (size : n < g^(m+1)) :
    ∃ c, Builds g n c ∧ q*w*(c-m) ≤ p*m := by
  have h₀ := log_room big
  rw [Nat.add_mul] at h₀
  let k := w-2*(w.log2+1)-1
  have hk : k+1+2*(w.log2+1)=w := by unfold k; omega
  obtain ⟨c,hc,bd⟩ := weighted_cap slope hg k hn size
  obtain ⟨h,hh⟩ := table_room hg (by omega) mw hk
  have hkv := Nat.mul_le_mul_right b (show k+1 ≤ w by omega)
  have hv : 0 < (k+1)*b-a := by
    have ha := slope.2.1
    have hb := slope.1
    have hp : 0 < k*b := Nat.mul_pos (by omega) hb
    rw [Nat.succ_mul]
    omega
  have ht := table_price (q:=q) h (Nat.le_trans (Nat.sub_le _ a) hkv)
  have he := table_price (q:=q) (t:=1) (by simpa using hh) hkv
  rw [Nat.mul_one] at he
  exact ⟨c,hc,combine hv bd ht he (room_scale big hk fit)⟩

end FanIn
