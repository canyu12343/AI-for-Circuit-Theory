import Std

/-!
第 4 节末支的旋转法。只证明交换环恒等式、满足明确条件时的模 3 下降和整数间距引理。
暂无 Laurent 环、商环具体构造、复根计数或 MCM 主定理的形式化。
-/

namespace QfSupRotation

universe u
variable {R : Type u} [Lean.Grind.CommRing R]

/-- 原文式 (2) 的两条非零级方程推出式 (3)。B 表示整个 UB 项。 -/
theorem componentRelation {x y z A B : R} (nz : ∀ c : R, A * c = 0 → c = 0)
    (h1 : y * A = -x * B) (h2 : z * A = -y * B) : y^2 = x * z := by
  have h := nz (y^2 - x*z) (by grind)
  grind

/-- 模 3 商无非零平方零元、乘 3 可消去、3 进分离。三条均为局部假设。 -/
structure ThreeProperties (R : Type u) [Lean.Grind.CommRing R] : Prop where
  reduce : ∀ x : R, (∃ y : R, x^2 = 3*y) → ∃ y : R, x = 3*y
  cancel : ∀ x : R, 3*x = 0 → x = 0
  separated : ∀ x : R, (∀ n : Nat, ∃ y : R, x = 3^n*y) → x = 0

theorem normStep (h : ThreeProperties R) {p q : R} (e : p^2+p*q+q^2 = 0) :
    ∃ x y : R, p = 3*x ∧ q = 3*y ∧ x^2+x*y+y^2 = 0 := by
  obtain ⟨t, ht⟩ := h.reduce (p-q) ⟨-p*q, by grind⟩
  have eq := h.cancel (q^2+3*q*t+3*t^2) (by grind)
  obtain ⟨y, hy⟩ := h.reduce q ⟨-q*t-t^2, by grind⟩
  have hp : p = 3*(y+t) := by grind
  refine ⟨y+t, y, hp, hy, ?_⟩
  apply h.cancel
  apply h.cancel
  grind

theorem normVanish (h : ThreeProperties R) {p q : R} (e : p^2+p*q+q^2 = 0) :
    p = 0 ∧ q = 0 := by
  have all (n : Nat) : ∀ u v : R, u^2+u*v+v^2 = 0 →
      ∃ a b : R, u = 3^n*a ∧ v = 3^n*b := by
    induction n with
    | zero =>
      intro u v _
      exact ⟨u, v, by grind, by grind⟩
    | succ n ih =>
      intro u v ev
      obtain ⟨x, y, hx, hy, hxy⟩ := normStep h ev
      obtain ⟨a, b, ha, hb⟩ := ih x y hxy
      refine ⟨a, b, ?_, ?_⟩ <;> rw [Lean.Grind.Semiring.pow_succ] <;> grind
  constructor
  · apply h.separated
    intro n
    obtain ⟨a, _, ha, _⟩ := all n p q e
    exact ⟨a, ha⟩
  · apply h.separated
    intro n
    obtain ⟨_, b, _, hb⟩ := all n p q e
    exact ⟨b, hb⟩

theorem quotientVanish (h : ThreeProperties R) {x y z : R}
    (sum : x+y+z = 0) (rel : y^2 = x*z) : x=0 ∧ y=0 ∧ z=0 := by
  obtain ⟨hx, hy⟩ := normVanish h (p := x) (q := y) (by grind)
  exact ⟨hx, hy, by grind⟩

theorem rotationProduct {x y z w : R} (rel : y^2=x*z) (hw : w^2+w+1=0) :
    (x+w*y+w^2*z)*(x+w^2*y+w*z)=(x+y+z)*(x-2*y+z) := by grind

theorem solvePair {h k w : R} (hw : w^2+w+1=0)
    (cancel : ∀ t : R, (w-w^2)*t=0 → t=0)
    (h1 : 1+w*h+w^2*k=0) (h2 : 1+w^2*h+w*k=0) : h=1 ∧ k=1 := by
  have he := cancel (h-k) (by grind)
  grind

theorem adjugate {h k w : R} (hw : w^2+w+1=0) :
    (1+w*h+w^2*k)*(1+w^2*h+w*k)=(1-h*k)+(k^2-h)+(h^2-k) := by grind

theorem expanded (f g h k : R) :
    (f+g+h+f*g*k)^2-(1+f*k+g*k+f*g*h)*(f*g+f*h+g*h+k) =
      (1-h*k)*(f^2+f*g+g^2)+(k^2-h)*(f^2*g^2-f-g)+(h^2-k)*(1-f*g*(f+g)) := by grind

#print axioms componentRelation
#print axioms quotientVanish
#print axioms rotationProduct
#print axioms solvePair
#print axioms adjugate
#print axioms expanded


/-- 三个互异的 t 倍数 0、c、d，宽度至多 2t 时只有三种排列类型。 -/
theorem widthAlternative (c d t : Int) (ht : 0 < t)
    (g0 : c ≤ -t ∨ t ≤ c) (g1 : d ≤ -t ∨ t ≤ d)
    (g2 : c-d ≤ -t ∨ t ≤ c-d)
    (hw : max 0 (max c d) - min 0 (min c d) ≤ 2*t) :
    c+d = 0 ∨ c = 2*d ∨ d = 2*c := by omega

theorem firstBranch {f g h k : R} (eq : k=h^2)
    (nz : ∀ x : R, (1-h^3)*x=0 → x=0)
    (p : (f+g+h+f*g*k)^2=(1+f*k+g*k+f*g*h)*(f*g+f*h+g*h+k)) :
    f^2+f*g+g^2 = h*(f^2*g^2-f-g) := by
  have hx := expanded f g h k
  have he := nz (f^2+f*g+g^2-h*(f^2*g^2-f-g)) (by grind)
  grind

theorem secondBranch {f g h k : R} (eq : h=k^2)
    (nz : ∀ x : R, (1-k^3)*x=0 → x=0)
    (p : (f+g+h+f*g*k)^2=(1+f*k+g*k+f*g*h)*(f*g+f*h+g*h+k)) :
    f^2+f*g+g^2 = k*(1-f*g*(f+g)) := by
  have hx := expanded f g h k
  have he := nz (f^2+f*g+g^2-k*(1-f*g*(f+g))) (by grind)
  grind

theorem firstBranchSpacing (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (sub : [2*a,a+b,2*b] ⊆ [c+2*a+2*b,c+a,c+b]) : a = b := by
  have h1 := sub (show 2*a ∈ [2*a,a+b,2*b] by simp)
  have h2 := sub (show a+b ∈ [2*a,a+b,2*b] by simp)
  have h3 := sub (show 2*b ∈ [2*a,a+b,2*b] by simp)
  simp at h1 h2 h3
  omega

theorem secondBranchSpacing (a b d : Int) (ha : a ≠ 0) (hb : b ≠ 0)
    (sub : [2*a,a+b,2*b] ⊆ [d,d+2*a+b,d+a+2*b]) : a = b := by
  have h1 := sub (show 2*a ∈ [2*a,a+b,2*b] by simp)
  have h2 := sub (show a+b ∈ [2*a,a+b,2*b] by simp)
  have h3 := sub (show 2*b ∈ [2*a,a+b,2*b] by simp)
  simp at h1 h2 h3
  omega

#print axioms widthAlternative
#print axioms firstBranch
#print axioms secondBranch
#print axioms firstBranchSpacing
#print axioms secondBranchSpacing

end QfSupRotation
