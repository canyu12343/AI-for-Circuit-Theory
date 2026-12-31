import GcReduce
namespace Fixed.Tri
open Ratios Low
open Single (ss dot)
variable {x : Nat} {u : Int} {w : Digits}

theorem wrap {a b : Nat} (ex : 0<x) (l : b < x) :
    (a+b)%x = a%x+b ∨ (a+b)%x+x = a%x+b := by
  rw [←Nat.mod_add_mod]
  have u:=Nat.mod_lt a ex
  by_cases z : a%x+b < x
  · exact .inl (Nat.mod_eq_of_lt z)
  right
  have q : a%x+b = a%x+b-x+x := by omega
  conv => lhs;lhs;arg 1;rw [q]
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt (show a%x+b-x < x by omega)]
  omega

theorem clearance (large : 40 ≤ x) (short : w.length ≤ 4) (v : Nat) :
    ∃ t≤20, ∀ a∈w, (v+t+a.2)%x+5 ≤ x := by
  let bad (a : Dig) := (x-1-(v+a.2)%x)/5
  have room : ∃ i, i∈List.range 5 ∧ i∉w.map bad := by
    apply Classical.byContradiction
    intro no
    have f : List.range 5 ⊆ w.map bad := fun {i} a =>
      Classical.byContradiction fun q => no ⟨i,a,q⟩
    have h := List.nodup_range.length_le_of_subset f
    simp at h;omega
  obtain ⟨i,e,a⟩ := room
  have b := List.mem_range.mp e
  refine ⟨5*i,by omega,?_⟩
  intro j m
  have ne : i ≠ (x-1-(v+j.2)%x)/5 := by
    intro u
    exact a (List.mem_map.mpr ⟨j,m,u.symm⟩)
  rw [show v+5*i+j.2=v+j.2+5*i by omega]
  have lt := Nat.mod_lt (v+j.2) (show 0<x by omega)
  have q0 := Nat.mod_lt (v+j.2+5*i) (show 0<x by omega)
  rcases wrap (a:=v+j.2) (b:=5*i) (x:=x) (by omega) (by omega) with q|q <;> omega

theorem estimate {k : Nat} (h : ∀ a∈w, a.2≤k) :
    -((w.length:Int)*2^k) ≤ ss w ∧ ss w ≤ (w.length:Int)*2^k := by
  induction w with
  | nil => simp [ss]
  | cons a w ih =>
    obtain ⟨b,g⟩ := a
    have A := List.forall_mem_cons.mp h
    have L := ih A.2
    have y:= Nat.pow_le_pow_right (n:=2) (by decide) A.1
    have u: (2:Int)^g≤2^k:=by
      have z := Int.ofNat_le.mpr y
      rw [Int.natCast_pow,Int.natCast_pow] at z
      exact z
    have t := Int.pow_pos (m:=g) (by decide : (0:Int)<2)
    rw [Single.Digits.ss_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    unfold dot;split <;> omega
end Fixed.Tri
