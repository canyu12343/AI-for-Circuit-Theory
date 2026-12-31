import Std

/-!
Binary weight and depth. The digit-cut identity is also what allows
pairing to preserve the exact weight of the input in the timed proof.
-/
namespace Shift.Positive

def wt (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + wt (n/2)
termination_by n
decreasing_by omega

@[simp] theorem wt_zero : wt 0 = 0 := by rw [wt,ite_eq_left rfl]

theorem wt_step (n : Nat) : wt n = n%2 + wt (n/2) := by
  by_cases h : n = 0
  · simp [h]
  · rw [wt,ite_eq_right h]

@[simp] theorem wt_one : wt 1 = 1 := by rw [wt_step]; simp

theorem wt_even (n : Nat) : wt (2*n) = wt n := by
  rw [wt_step, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have : 2*n%2 = 0 := by omega
  rw [this,Nat.zero_add]

theorem wt_scale (p n : Nat) : wt (2^p*n) = wt n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^p),Nat.mul_assoc,wt_even,ih]

theorem wt_pos {n : Nat} (h : 0 < n) : 0 < wt n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [wt_step n]
    by_cases ho : n%2=1
    · omega
    · have := ih (n/2) (by omega) (by omega)
      omega

theorem wt_succ (n : Nat) : wt (n+1) ≤ wt n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [wt_step (n+1),wt_step n]
    by_cases ho : n%2=1
    · have := ih (n/2) (by omega)
      rw [show (n+1)/2=n/2+1 by omega]
      omega
    · rw [show (n+1)/2=n/2 by omega]
      omega

theorem wt_add (a b : Nat) : wt (a+b) ≤ wt a+wt b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases az : a=0
    · simp [az]
    have sub := ih (a/2) (by omega) (b/2)
    rw [wt_step (a+b),wt_step a,wt_step b]
    by_cases carry : a%2+b%2=2
    · rw [show (a+b)/2=a/2+b/2+1 by omega]
      have := wt_succ (a/2+b/2)
      omega
    · rw [show (a+b)/2=a/2+b/2 by omega]
      omega

theorem wt_low {u b : Nat} (h : u < 2^b) (v : Nat) :
    wt (u+2^b*v) = wt u+wt v := by
  induction b generalizing u with
  | zero =>
    have : u=0 := by rw [Nat.pow_zero] at h; omega
    simp [this]
  | succ b ih =>
    rw [Nat.pow_succ] at h
    have t := ih (u:=u/2) (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (2^b),Nat.mul_assoc,
      wt_step (u+2*(2^b*v)),Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2),t,wt_step u,Nat.add_assoc]

theorem wt_cut (x b : Nat) : wt x = wt (x%2^b)+wt (x/2^b) := by
  have hh := wt_low (Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 2) (n:=b))) (x/2^b)
  rw [Nat.mod_add_div] at hh
  exact hh

theorem wt_width {x b : Nat} (h : x < 2^b) : wt x ≤ b := by
  induction b generalizing x with
  | zero =>
    have : x=0 := by rw [Nat.pow_zero] at h; omega
    simp [this]
  | succ b ih =>
    rw [Nat.pow_succ] at h
    have := ih (x:=x/2) (by omega)
    rw [wt_step x]
    omega

/-- Halve the number of set bits of an odd value by splitting its integer sum. -/
theorem split_weight {x : Nat} (h : x%2=1) (big : 1<x) :
    ∃ y z, x=y+z ∧ 0<y ∧ 0<z ∧ 2*wt y≤wt x+1 ∧ 2*wt z≤wt x+1 := by
  have cut : ∀ n m : Nat, m ≤ wt n →
      ∃ y z, n=y+z ∧ wt y=m ∧ wt z=wt n-m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro m hm
      by_cases mz : m=0
      · exact ⟨0,n,by omega,by simp [mz],by simp [mz]⟩
      have nz : n≠0 := by intro eq; simp [eq] at hm; omega
      have step := wt_step n
      obtain ⟨u,v,eq,pu,pv⟩ := ih (n/2) (by omega) (m-n%2) (by omega)
      have e : n = n%2+2*u+2*v := by omega
      refine ⟨n%2+2*u,2*v,e,?_,?_⟩
      · have lo := wt_low (b:=1) (u:=n%2) (by simp; omega) u
        rw [show (2:Nat)^1=2 by rfl] at lo
        rw [lo,pu]
        by_cases ho : n%2=1
        · rw [ho,wt_one]
          omega
        · rw [show n%2=0 by omega,wt_zero]
          omega
      · rw [wt_even,pv]
        omega
  have pos := wt_pos (n:=x/2) (by omega)
  have step := wt_step x
  obtain ⟨y,z,eq,hy,hz⟩ := cut x (wt x/2) (by omega)
  refine ⟨y,z,eq,?_,?_,by omega,by omega⟩
  · by_cases t : y=0
    · rw [t,wt_zero] at hy; omega
    · omega
  · by_cases t : z=0
    · rw [t,wt_zero] at hz; omega
    · omega

/-- The least depth of a plain balanced sum of n positive terms. -/
def rank (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem rank_spec (n : Nat) : n ≤ 2^rank n := by
  unfold rank
  split
  · rw [Nat.pow_zero]
    assumption
  · have := Nat.lt_log2_self (n:=n-1)
    omega

theorem rank_min {n d : Nat} (h : n ≤ 2^d) : rank n ≤ d := by
  unfold rank
  split
  · omega
  · exact (Nat.log2_lt (n:=n-1) (by omega)).mpr (by omega)

theorem rank_price {n : Nat} (h : 0 < n) : 2^rank n ≤ 2*n := by
  unfold rank
  split
  · rw [Nat.pow_zero]; omega
  · rw [Nat.pow_succ]
    have := Nat.log2_self_le (n:=n-1) (by omega)
    omega

end Shift.Positive
