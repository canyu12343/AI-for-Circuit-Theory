import QfMinor

/-!
An elementary determinant bound by grouping columns in pairs.
Two columns bounded by a and b are replaced by their scaled sum and
difference. The pointwise total magnitude is at most 2ab, and two
distinct rows must be used in a nonzero Laplace term.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
variable {I : Type} {x y : Vec I} {rs : List I} {m : Form I} {v : Nat}

def weight (x : Vec I) : List I → Nat
  | [] => 0
  | i::t => (x i).natAbs + weight x t

def cross (x y : Vec I) : List I → Nat
  | [] => 0
  | i::t => (x i).natAbs * weight y t + (y i).natAbs * weight x t + cross x y t

private theorem single_estimate (x : Vec I) (rs : List I)
    (h : ∀ t : List I, t.length + 1 = rs.length → (m t).natAbs ≤ v) :
    (ext x m rs).natAbs ≤ weight x rs * v := by
  induction rs generalizing m with
  | nil => simp [ext,weight]
  | cons i t ih =>
    rw [ext,weight,Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (h t rfl)
    exact ih (m := fun s => m (i::s)) (fun s len => h _ (by simp [len]))

theorem pair_estimate (x y : Vec I) (rs : List I)
    (h : ∀ t : List I, t.length + 2 = rs.length → (m t).natAbs ≤ v) :
    (ext x (ext y m) rs).natAbs ≤ cross x y rs * v := by
  induction rs generalizing m with
  | nil => simp [ext,cross]
  | cons i t ih =>
    have cap : ∀ s : List I, s.length + 1 = t.length → (m s).natAbs ≤ v :=
      fun s len => h _ (by simp only [List.length_cons]; omega)
    simp only [ext]
    rw [ext_linear,cross,Nat.add_assoc,Nat.add_mul,Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ?_ (Nat.le_trans
      (Int.natAbs_sub_le _ _) (Nat.add_le_add ?_ ?_)))
    · rw [Int.natAbs_mul,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (single_estimate _ _ cap)
    · rw [Int.natAbs_mul,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (single_estimate _ _ cap)
    exact ih (m := fun s => m (i::s)) (fun s len => h _ (by simp only [List.length_cons]; omega))

private theorem endpoint (a b c d T : Nat) (h : a+b ≤ T) :
    a*c + b*d ≤ T*c ∨ a*c + b*d ≤ T*d := by
  by_cases e : d ≤ c
  · left
    have s := Nat.mul_le_mul_right c h
    rw [Nat.add_mul] at s
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left b e) _) s
  right
  have s := Nat.mul_le_mul_right d h
  rw [Nat.add_mul] at s
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega : c ≤ d)) _) s

/-- The maximum occurs when each row spends its entire allowance on
    one of the two columns. External linear weights allow induction. -/
theorem cross_round {T : Nat} (h : ∀ i, (x i).natAbs + (y i).natAbs ≤ T)
    (rs : List I) (c d : Nat) :
    ∃ p q : Nat, p + q = rs.length ∧
      cross x y rs + c * weight x rs + d * weight y rs ≤
        (p*T)*(q*T) + c*(p*T) + d*(q*T) := by
  induction rs generalizing c d with
  | nil => exact ⟨0,0,rfl,by simp [cross,weight]⟩
  | cons i t ih =>
    let a := (x i).natAbs
    let b := (y i).natAbs
    obtain ⟨p,q,len,le⟩ := ih (c+b) (d+a)
    have base :
        cross x y (i::t) + c * weight x (i::t) + d * weight y (i::t) ≤
        (p*T)*(q*T) + c*(p*T) + d*(q*T) + (a*(q*T+c) + b*(p*T+d)) := by
      simp only [cross,weight]
      change a * _ + b * _ + _ + c * (a + _) + d * (b + _) ≤ _
      have step := Nat.add_le_add_right le (c*a + d*b)
      grind only
    rcases endpoint a b (q*T+c) (p*T+d) T (h i) with ex | ey
    · refine ⟨p+1,q,by simp only [List.length_cons]; omega, ?_⟩
      refine Nat.le_trans base (Nat.le_trans (Nat.add_le_add_left ex _) ?_)
      exact Nat.le_of_eq (by grind only)
    refine ⟨p,q+1,by simp only [List.length_cons]; omega, ?_⟩
    refine Nat.le_trans base (Nat.le_trans (Nat.add_le_add_left ey _) ?_)
    exact Nat.le_of_eq (by grind only)

theorem cross_le {T : Nat} (h : ∀ i, (x i).natAbs + (y i).natAbs ≤ T)
    (rs : List I) : cross x y rs ≤ (rs.length^2 / 4) * T^2 := by
  obtain ⟨p,q,len,l⟩ := cross_round h rs 0 0
  simp only [Nat.zero_mul,Nat.add_zero] at l
  have pq : p*q ≤ rs.length^2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by decide),← len]
    rcases Nat.le_total p q with hp|hq
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hp
      grind only
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
    grind only
  refine Nat.le_trans l ?_
  rw [show p*T*(q*T) = p*q*T^2 by grind only]
  exact Nat.mul_le_mul_right _ pq

theorem ext_mix (x y : Vec I) (a b : Int) (m : Form I) (rs : List I) :
    ext (fun i => a*x i + b*y i) m rs = a*ext x m rs + b*ext y m rs := by
  induction rs generalizing m with
  | nil => simp [ext]
  | cons i t ih => simp only [ext,ih]; grind only

theorem ext_inner (x : Vec I) (m n : Form I) (a b : Int) (rs : List I) :
    ext x (fun s => a*m s + b*n s) rs = a*ext x m rs + b*ext x n rs := by
  induction rs generalizing m n with
  | nil => simp [ext]
  | cons i t ih =>
    simp only [ext]
    rw [ih (fun s => m (i::s)) (fun s => n (i::s))]
    grind only

theorem pair_transform (x y : Vec I) (a b : Int) (m : Form I) (rs : List I) :
    ext (fun i => b*x i + (-a)*y i) (ext (fun i => b*x i + a*y i) m) rs =
    2*a*b*ext x (ext y m) rs := by
  have xx : ext x (ext x m) rs = 0 := by have := ext_swap x x m rs; omega
  have yy : ext y (ext y m) rs = 0 := by have := ext_swap y y m rs; omega
  have h : ext (fun i => b*x i + a*y i) m =
      fun t => b*ext x m t + a*ext y m t := funext (ext_mix x y b a m)
  rw [ext_mix,h,ext_inner,ext_inner,xx,yy,ext_swap y x]
  grind only

theorem pair_bound {a b : Nat}
    (hx : ∀ i, (x i).natAbs ≤ a) (hy : ∀ i, (y i).natAbs ≤ b)
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t : List I, t.length + 2 = rs.length → (m t).natAbs ≤ v) :
    (ext x (ext y m) rs).natAbs ≤ 2*(rs.length^2/4)*a*b*v := by
  let u := fun i => (b:Int)*x i + (-(a:Int))*y i
  let w := fun i => (b:Int)*x i + (a:Int)*y i
  have cap : ∀ i, (u i).natAbs + (w i).natAbs ≤ 2*a*b := by
    intro i
    have e : ((b:Int)*x i).natAbs ≤ a*b := by
      rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm a b]
      exact Nat.mul_le_mul_left _ (hx _)
    have f : ((a:Int)*y i).natAbs ≤ a*b := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (hy _)
    unfold u w
    rw [Int.neg_mul,Nat.mul_assoc]
    omega
  have t := Nat.le_trans (pair_estimate u w rs h)
    (Nat.mul_le_mul_right v (cross_le cap rs))
  unfold u w at t
  rw [pair_transform,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Int.natAbs_natCast,show (2:Int).natAbs = 2 from rfl] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) hb)
  exact Nat.le_trans t (Nat.le_of_eq (by grind only))

/-- Determinant bound on the unit cube. The first six values are
    1, 1, 2, 4, 16 and 48. -/
def cube : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => 2*((n+2)^2/4)*cube n

theorem cube_step (n : Nat) : cube n ≤ cube (n+1) := by
  match n with
  | 0 => exact Nat.le_refl _
  | 1 => decide
  | n+2 =>
    have ih := cube_step n
    change 2*((n+2)^2/4)*cube n ≤ 2*((n+3)^2/4)*cube (n+1)
    apply Nat.mul_le_mul _ ih
    apply Nat.mul_le_mul_left
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) _)

theorem cube_mono {a b : Nat} (h : a ≤ b) : cube a ≤ cube b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (cube_step _)

abbrev Col (I : Type) := Vec I × Nat
def product (A : List (Col I)) := (A.map Prod.snd).prod
def cubeCols (A : List (Col I)) :=
  ∀ x ∈ A, 0 < x.2 ∧ ∀ i, (x.1 i).natAbs ≤ x.2

theorem cube_minor {rs : List I} {A : List (Col I)} (h : cubeCols A) (len : rs.length = A.length) :
    (minor (A.map Prod.fst) rs).natAbs ≤ cube A.length * product A := by
  match A with
  | [] => cases rs <;> simp_all [minor,cube,product]
  | [x] =>
    obtain ⟨a,b⟩ := h x List.mem_cons_self
    cases rs with
    | nil => contradiction
    | cons i t =>
      have t0 : t = [] := by simpa using len
      subst t
      simpa [minor,ext,cube,product] using b i
  | x::y::A =>
    obtain ⟨hx,u⟩ := h x List.mem_cons_self
    obtain ⟨hy,w⟩ := h y (by simp)
    have tail : cubeCols A := fun z hz => h z (by simp [hz])
    have b : ∀ t : List I, t.length+2=rs.length →
        (minor (A.map Prod.fst) t).natAbs ≤ cube A.length * product A := by
      intro t a
      apply cube_minor tail
      simp only [List.length_cons] at len
      omega
    have t := pair_bound u w hx hy b
    simp only [List.map_cons,minor,List.length_cons,cube]
    rw [len,List.length_cons,List.length_cons] at t
    exact Nat.le_trans t (Nat.le_of_eq (by simp only [product,List.map_cons,List.prod_cons]; grind only))

end Breakpoint.Tight
