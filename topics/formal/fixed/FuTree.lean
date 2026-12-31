import FuRep
import FaLabels

namespace Fixed.Build
open Ratios Four.Power

/-- Full binary tree on n unit leaves. Each n≥2 splits into floor(n/2)
    and ceil(n/2), exactly as in the instance generator. The second
    index bounds arithmetic depth. All stored labels are bounded by cap. -/
inductive TreeBelow (cap : Int) : Nat → Nat → Int → Prop
  | leaf {depth : Nat} (one : 1 ≤ cap) : TreeBelow cap 1 depth 1
  | fork {n depth : Nat} {x y z : Int} (two : 2 ≤ n)
      (left : TreeBelow cap (n/2) depth x) (right : TreeBelow cap (n-n/2) depth y)
      (gate : RealGate x y z) (small : z ≤ cap) : TreeBelow cap n (depth+1) z

abbrev Tree (n depth : Nat) (x : Int) := TreeBelow x n depth x

theorem binary_pos {l : List Nat} (live : 0<l.length) : 0 < binary l := by
  cases l with
  | nil => simp at live
  | cons x xs =>
    rw [binary_cons]
    have := binary_nonneg xs
    have p : (0:Int) < 2^x := Int.pow_pos (by decide)
    omega

namespace TreeBelow
variable {l : List Nat} {d : Nat} {cap : Int}

theorem single (p : Rep (binary l)) (len : l.length=1)
    (small : binary l ≤ cap) : TreeBelow cap l.length d p.value := by
  obtain ⟨i,e⟩ := List.length_eq_one_iff.mp len
  have u : binary l = 2^i := by rw [e,binary_cons,binary_nil,Int.add_zero]
  have h := binary_pos (l:=l) (by omega)
  rw [p.unit u,len]
  exact .leaf (by omega)

theorem build (p : Rep (binary l)) (live : 0<l.length)
    (fit : l.length ≤ 2^d) (small : binary l ≤ cap) :
    TreeBelow cap l.length d p.value := by
  induction d generalizing l with
  | zero =>
    rw [Nat.pow_zero] at fit
    exact single p (by omega) small
  | succ d ih =>
    by_cases one : l.length=1
    · exact single p one small
    let a := l.take (l.length/2)
    let b := l.drop (l.length/2)
    have la : a.length=l.length/2 := by unfold a;rw [List.length_take];omega
    have lb : b.length=l.length-l.length/2 := List.length_drop
    have va := binary_pos (l:=a) (by omega)
    have vb := binary_pos (l:=b) (by omega)
    have eq : binary a + binary b = binary l := by
      rw [←binary_append,List.take_append_drop]
    let u := Rep.normalize (binary a) (by omega)
    let v := Rep.normalize (binary b) (by omega)
    rw [Nat.pow_succ] at fit
    have ta := ih u (by omega) (by omega) (by omega)
    have tb := ih v (by omega) (by omega) (by omega)
    rw [la] at ta
    rw [lb] at tb
    have g : Gate (binary a) (binary b) (binary l) :=
      ⟨Shift.one,Shift.one,Shift.one,by simpa using eq⟩
    have bound := p.small
    rw [Int.natAbs_of_nonneg (binary_nonneg l)] at bound
    exact .fork (by omega) ta tb (u.gate v p g) (by omega)

theorem build_odd (odd : Odd (binary l)) (live : 0<l.length) (fit : l.length ≤ 2^d) :
    Tree l.length d (binary l) :=
  build (Rep.plain odd) live fit (Int.le_refl _)

end TreeBelow

def height : Label → Nat
  | .a | .b | .c => 2
  | .ab | .ac | .bc | .d => 3

theorem label_odd (s : Label) : Odd s.value := ⟨s.pos,s.odd⟩
theorem guard_odd_pos : Odd guardOdd := ⟨guard_pos,guard_odd⟩

theorem label_tree (s : Label) : Tree s.need (height s) s.value := by
  rw [←s.length]
  apply TreeBelow.build_odd (l:=s.bits) (label_odd s)
  · rw [s.length]
    cases s <;> decide
  rw [s.length]
  cases s <;> decide

theorem guard_tree : Tree 32 5 guardOdd := by
  rw [←guard_length]
  apply TreeBelow.build_odd (l:=guardBits) guard_odd_pos <;> rw [guard_length] <;> decide

#print axioms TreeBelow.build
#print axioms label_tree
#print axioms guard_tree
end Fixed.Build
