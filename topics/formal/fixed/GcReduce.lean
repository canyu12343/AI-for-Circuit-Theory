import GcCong

namespace Fixed.Tri
open Ratios Low
open Single (dot ss)
variable {x : Nat} {u : Int} {w : Digits}

theorem Bin.reducePow (h : Bin x u) (n : Nat) :
    EqM u (2^n) (2^(n%x)) ∨ EqM u (2^n) (-(2^(n%x))) := by
  have tail (i : Nat) : EqM u (2^(x*i)) 1 ∨ EqM u (2^(x*i)) (-1) := by
    induction i with
    | zero => rw [Nat.mul_zero,Int.pow_zero];exact Or.inl (.same _)
    | succ i ih =>
      rw [Nat.mul_succ,Int.pow_add]
      rcases ih with e|e <;> rcases h.reduce with a|a <;>
        first | exact Or.inl ((e.mul a).chain (.ofEq (by decide)))
              | exact Or.inr ((e.mul a).chain (.ofEq (by decide)))
  have v : 2^n=(2:Int)^(n%x)*2^(x*(n/x)) := by rw [←Int.pow_add,Nat.mod_add_div]
  rw [v]
  rcases tail (n/x) with q|q
  · exact Or.inl ((q.scale _).chain (.ofEq (by simp)))
  exact Or.inr ((q.scale _).chain (.ofEq (by simp)))

def good (u : Int) (x k : Nat) (a : Dig) :=
    EqM u (2^k*(if a.1 then dot a.2 else -dot a.2)) (2^((k+a.2)%x))

theorem Bin.rotate (h : Bin x u) (w : Digits) (k : Nat) :
    ∃ l : Digits, l.map Prod.snd=w.map (fun a => (k+a.2)%x) ∧ EqM u (2^k*ss w) (ss l) ∧
      ((∀ a∈l,a.1=true) → ∀ a∈w, good u x k a) := by
  induction w with
  | nil => exact ⟨[],rfl,.ofEq (by simp [ss]),by simp⟩
  | cons a w ih =>
    obtain ⟨s,n⟩ := a
    obtain ⟨l,v,e,z⟩ := ih
    have step : ∃ r : Bool, EqM u
        (2^k*(if s then dot n else -dot n))
        (if r then dot ((k+n)%x) else -dot ((k+n)%x)) := by
      cases s
      · rcases h.reducePow (k+n) with f|f
        · exact ⟨false,by simpa [Int.mul_neg,dot,←Int.pow_add] using f.neg⟩
        exact ⟨true,by simpa [Int.mul_neg,dot,←Int.pow_add] using f.neg⟩
      rcases h.reducePow (k+n) with f|f
      · exact ⟨true,by simpa [dot,←Int.pow_add] using f⟩
      exact ⟨false,by simpa [dot,←Int.pow_add] using f⟩
    obtain ⟨b,p⟩ := step
    refine ⟨(b,(k+n)%x)::l,by simp [v],?_,?_⟩
    · rw [Single.Digits.ss_cons,Single.Digits.ss_cons,Int.mul_add]
      exact p.plus e
    intro nonneg
    obtain ⟨hb,nl⟩ := List.forall_mem_cons.mp nonneg
    refine List.forall_mem_cons.mpr ⟨?_,z nl⟩
    change b=true at hb
    subst b
    exact p

theorem Bin.move (h : Bin x u) (large : 1≤x) (n : Nat) :
    ∃ v : Nat, EqM u (2^v*2^n) 1 := by
  let k:= 2*x*(n+1)
  have l : n ≤ k := by
    unfold k
    have := Nat.mul_le_mul_right (n+1) (show 1≤2*x by omega)
    omega
  refine ⟨k-n,?_⟩
  rw [←Int.pow_add,Nat.sub_add_cancel l]
  unfold k
  rw [Int.pow_mul]
  exact (h.double.powers (n+1)).chain (.ofEq Int.one_pow)
end Fixed.Tri
