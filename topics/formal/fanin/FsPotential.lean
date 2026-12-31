import FsBridge

/-!
Integer potential for greedy digit packing. If n=qm+t with 0≤t<q
and q=g-1, its potential is g^m (t+1). Appending a digit c≤q
multiplies the potential by no more than c+1. No real logarithms or
asymptotics enter the resulting bridge bound.
-/
namespace FanIn.Star

def Fits (g n B : Nat) : Prop :=
  ∃ m t, t<g-1 ∧ n=(g-1)*m+t ∧ g^m*(t+1)≤B

variable {g q n m B c t r : Nat}

private theorem carry_cost (hc : c≤q) (ht : t≤q) (carry : q≤t+c) :
    (q+1)*(t+c-q+1)≤(t+1)*(c+1) := by
  have k := Nat.mul_le_mul_right (q-c) ht
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at k
  have a := Nat.mul_le_mul_left t hc
  have b := Nat.mul_le_mul_left q hc
  have z := Nat.mul_le_mul_left q carry
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
    Nat.mul_sub_left_distrib,Nat.mul_comm t q] at a b k z ⊢
  omega

theorem Fits.init (hg : 2≤g) (pos : 1≤B) : Fits g 0 B :=
  ⟨0,0,by omega,by simp,by simpa using pos⟩

theorem Fits.append (h : Fits g n B) (count : c<g) :
    Fits g (n+c) (B*(c+1)) := by
  obtain ⟨m,t,ht,len,bound⟩ := h
  have large := Nat.mul_le_mul_right (c+1) bound
  rw [Nat.mul_assoc] at large
  by_cases carry : g-1≤t+c
  · refine ⟨m+1,t+c-(g-1),by omega,by rw [Nat.mul_succ]; omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans _ large
    apply Nat.mul_le_mul_left
    have := carry_cost (q:=g-1) (c:=c) (t:=t) (by omega) (by omega) carry
    rw [show g-1+1=g by omega] at this
    exact this
  · refine ⟨m,t+c,by omega,by omega,?_⟩
    apply Nat.le_trans _ large
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem Fits.raise {A : Nat} (h : Fits g n B) (le : B≤A) : Fits g n A := by
  obtain ⟨m,t,small,len,cap⟩ := h
  exact ⟨m,t,small,len,Nat.le_trans cap le⟩

theorem Fits.capacity (h : Fits g n B) (hg : 2≤g) (cap : B<2*g^r) :
    n≤(g-1)*r := by
  obtain ⟨m,t,small,len,le⟩ := h
  have high := Nat.lt_of_le_of_lt le cap
  rcases Nat.lt_trichotomy m r with lt|eq|gt
  · have step := Nat.mul_le_mul_left (g-1) (show m+1≤r from lt)
    rw [Nat.mul_succ] at step
    omega
  · subst m
    by_cases u : t=0
    · omega
    have z := Nat.mul_le_mul_left (g^r) (show 2≤t+1 by omega)
    rw [Nat.mul_comm (g^r) 2] at z
    omega
  · have reach := Nat.pow_le_pow_right (show 0<g by omega) (show r+1≤m from gt)
    rw [Nat.pow_succ,Nat.mul_comm (g^r)] at reach
    have a := Nat.mul_le_mul_right (g^r) hg
    have b := Nat.mul_le_mul_left (g^m) (show 1≤t+1 by omega)
    rw [Nat.mul_one] at b
    omega

end FanIn.Star
