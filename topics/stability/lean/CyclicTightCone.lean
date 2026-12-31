import CyclicTightSix

/-!
Separate one-output calculation. The raw final multiplier contributes
a column e. A term is either a target monomial with all helper bits zero,
or it uses the multiplier and an arbitrary binary path.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 950000
variable {I : Type} {A : List (Vec I)} {rs : List I} {e y : Vec I} {L : Nat}

private theorem ext_times (x : Vec I) (m : Form I) (a : Int) (rs : List I) :
    ext x (fun s => a*m s) rs = a*ext x m rs := by
  simpa only [Int.zero_mul,Int.add_zero] using ext_inner x m m a 0 rs

private theorem ext_row_scale (s x : Vec I) (m : Form I) (rs : List I) :
    ext (fun i => s i*x i) (fun t => (t.map s).prod * m t) rs =
      (rs.map s).prod * ext x m rs := by
  induction rs generalizing m with
  | nil => simp [ext]
  | cons i t ih =>
    simp only [ext,List.map_cons,List.prod_cons,Int.mul_assoc]
    rw [ext_times]
    rw [ih (fun u => m (i::u))]
    grind only

theorem row_scale (s : Vec I) (A : List (Vec I)) (rs : List I) :
    minor (A.map (fun x i => s i*x i)) rs = (rs.map s).prod * minor A rs := by
  induction A generalizing rs with
  | nil => cases rs <;> simp [minor]
  | cons x A ih =>
    rw [List.map_cons,minor,minor,show minor (A.map (fun x i => s i*x i)) =
        fun t => (t.map s).prod * minor A t from funext ih]
    exact ext_row_scale s x _ _

theorem strip_head (e : Vec I) (A : List (Vec I)) :
    minor (e :: A.map (fun x i => x i-e i)) = minor (e::A) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    funext t
    simp only [List.map_cons,minor]
    rw [ext_swap,ext_swap e x]
    simp only [minor] at ih
    rw [ih]
    have eq := minor_sub [] (e::A) x e t
    simp only [List.nil_append] at eq
    rw [duplicate (x:=e) (A:=e::A) List.mem_cons_self] at eq
    simp only [minor,Int.sub_zero] at eq
    rw [eq]

def mult (e : Vec I) : Vec I := fun i => 1 + ((e i).natAbs:Int)
def centreCol (e x : Vec I) := fun i => mult e i*x i-e i
def Cone (e : Vec I) (A : List (Vec I)) :=
  ∀ x∈A, ∀ i, (centreCol e x i).natAbs ≤ 1

theorem bit_difference (p q x y : Int) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hx : 0 ≤ x ∧ x ≤ p) (hy : 0 ≤ y ∧ y ≤ q) :
    (p-q).natAbs ≤ 1 ∧
    ((1+((p-q).natAbs:Int))*(x-y)-(p-q)).natAbs ≤ 1 := by
  have choice : p-q=0 ∨ p-q=1 ∨ p-q= -1 := by omega
  rcases choice with a|a|a <;> rw [a] <;> simp <;> omega

private theorem mult_count (e : Vec I) (b : ∀ i, (e i).natAbs ≤ 1) (rs : List I) :
    (rs.map (mult e)).prod = (2:Int)^weight e rs := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    rw [List.map_cons,List.prod_cons,weight,Int.pow_add,ih]
    have h : (e i).natAbs=0 ∨ (e i).natAbs=1 := by have := b i; omega
    rcases h with h|h <;> simp [mult,h]

theorem cone_identity (e y : Vec I) (A : List (Vec I)) (rs : List I)
    (b : ∀ i, (e i).natAbs ≤ 1) :
    (2:Int)^weight e rs * minor (e::y::A) rs =
      2*minor (e::(fun i => mult e i*y i)::A.map (centreCol e)) rs := by
  rw [← mult_count e b,← row_scale]
  let C := A.map (fun x i => mult e i*x i)
  let w := fun i => mult e i*y i
  have he : (fun i => mult e i*e i) = fun i => 2*e i + 0*e i := by
    funext i
    have h : e i=0 ∨ e i=1 ∨ e i= -1 := by have := b i; omega
    rcases h with h|h|h <;> simp [mult,h]
  simp only [List.map_cons,he]
  change minor ((fun i => 2*e i + 0*e i)::w::C) rs = _
  have f := minor_mix [] (w::C) e e 2 0 rs
  simp only [List.nil_append,Int.zero_mul,Int.add_zero] at f
  simp only [Int.zero_mul,Int.add_zero]
  rw [f,← strip_head e (w::C),List.map_cons]
  have t := minor_sub [e] (C.map (fun x i => x i-e i)) w e rs
  simp only [List.cons_append,List.nil_append] at t
  rw [duplicate (x:=e) (A:=e::_) List.mem_cons_self,Int.sub_zero] at t
  rw [t]
  simp only [C,List.map_map,Function.comp_def]
  rfl

private theorem cross_hit (e y : Vec I) (b : ∀ i,(e i).natAbs ≤ 1)
    (h : ∀ i,(y i).natAbs ≤ L) (rs : List I) :
    let u := fun i => ((e i).natAbs:Int)*y i
    weight u rs ≤ weight e rs * L ∧
      cross e u rs + weight e rs * L ≤ weight e rs * weight e rs * L := by
  induction rs with
  | nil => simp [weight,cross]
  | cons i t ih =>
    dsimp only at ih ⊢
    simp only [cross,weight,Int.natAbs_mul,Int.natAbs_natCast]
    have f : (e i).natAbs=0 ∨ (e i).natAbs=1 := by have := b i; omega
    rcases f with f|f
    · simp only [f,Nat.zero_mul,Nat.zero_add]
      exact ih
    simp only [f,Nat.one_mul]
    have p := h i
    have t' := Nat.mul_le_mul_right (weight e t) p
    grind only

theorem short_plain (h : ∀ x∈A, ∀ i, (x i).natAbs≤1) (len : rs.length=A.length) :
    (minor A rs).natAbs ≤ shortCube A.length := by
  let B := A.map (fun x => (x,1))
  have b : cubeCols B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨Nat.zero_lt_one,h x hx⟩
  have t := short_minor b (show rs.length=B.length by simp [B,len])
  have p : product B=1 := by
    unfold B product
    clear t b h len
    induction A with
    | nil => rfl
    | cons x A ih => simp only [List.map_cons,List.prod_cons,Nat.one_mul,ih]
  rw [p] at t
  simpa [B,Function.comp_def] using t

theorem short_augmented (h : ∀ x∈A, ∀ i, (x i).natAbs≤1)
    (hy : ∀ i,(y i).natAbs ≤ L) (len : rs.length=A.length+1) :
    (minor (y::A) rs).natAbs ≤ L * shortCube (A.length+1) := by
  apply sign_col [] A rs (shortCube (A.length+1)) _ hy
  intro x sx
  apply short_plain _ len
  intro z hz
  rcases List.mem_cons.mp hz with rfl|m
  · intro i
    have := sx i
    omega
  exact h z m

theorem power_budget (m : Nat) :
    2*m ≤ 2^m ∧ 2*m*(m+1) ≤ 3*2^m := by
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n+3 =>
    obtain ⟨a,b⟩ := power_budget (n+2)
    rw [Nat.pow_succ]
    constructor
    · omega
    have u : 2*(n+3)*(n+3+1) ≤ 2*(n+2)*(n+2+1)*2 := by grind only
    exact Nat.le_trans u (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b)

theorem cone_budget (m u v : Nat) (h : 2*v ≤ u) :
    2*(m*u + m*(m-1)*v) ≤ 2^m*(u+v) := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a,b⟩ := power_budget m
  have low := Nat.add_le_add (Nat.mul_le_mul_right v b) (Nat.mul_le_mul_right c a)
  have t : m*(m-1) + m = m*m := by cases m <;> simp <;> grind only
  have w : 2*(m*(2*v+c) + m*(m-1)*v) = 2*m*(m+1)*v + 2*m*c := by grind only
  rw [w]
  exact Nat.le_trans low (Nat.le_of_eq (by grind only))

/-- u bounds the next-order ternary determinant, v bounds the order
    of the helper block. The auxiliary first column adds only v*L to
    the u*L bound for the augmented determinant. -/
theorem cone_bound (he : ∀ i,(e i).natAbs ≤ 1) (ha : Cone e A)
    (hy : ∀ i,(y i).natAbs ≤ L) (len : rs.length=A.length+2)
    {u v : Nat} (large : shortCube (A.length+1)≤u) (small : shortCube A.length≤v)
    (gap : 2*v ≤ u) :
    (minor (e::y::A) rs).natAbs ≤ (u+v)*L := by
  let C := A.map (centreCol e)
  let w := fun i => ((e i).natAbs:Int)*y i
  let m := weight e rs
  have cl : C.length=A.length := List.length_map _
  have b : ∀ x∈C, ∀ i,(x i).natAbs≤1 := by
    intro x hx
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hx
    exact ha _ mem
  have t : (minor (e::y::C) rs).natAbs ≤ m*(L*u) := by
    apply ext_sub e
    intro a _ n
    have z := short_augmented b hy (show a.length=C.length+1 by omega)
    rw [cl] at z
    exact Nat.le_trans z (Nat.mul_le_mul_left _ large)
  have z : (minor (e::w::C) rs).natAbs ≤ m*(m-1)*L*v := by
    have s : cross e w rs ≤ m*(m-1)*L := by
      have f := (cross_hit e y he hy rs).2
      change cross e w rs + m*L ≤ m*m*L at f
      have g : m*(m-1)+m=m*m := by cases m <;> simp <;> grind only
      rw [← g,Nat.add_mul] at f
      omega
    refine Nat.le_trans (pair_estimate e w rs (m:=minor C) (v:=v) ?_) (Nat.mul_le_mul_right _ s)
    intro a n
    have d := short_plain b (show a.length=C.length by omega)
    rw [cl] at d
    exact Nat.le_trans d small
  have plus : minor (e::(fun i => mult e i*y i)::C) rs =
      minor (e::y::C) rs + minor (e::w::C) rs := by
    have f := minor_add [e] C y w rs
    simpa only [List.cons_append,List.nil_append,mult,Int.add_mul,Int.one_mul,w] using f
  have eq := cone_identity e y A rs he
  rw [plus] at eq
  have ab := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,show (2:Int).natAbs=2 from rfl] at ab
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  rw [show m = weight e rs from rfl,ab]
  refine Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add t z))) ?_
  have final := Nat.mul_le_mul_right L (cone_budget m u v gap)
  change _ ≤ 2^m*((u+v)*L)
  rw [← Nat.mul_assoc (2^m)]
  exact Nat.le_trans (Nat.le_of_eq (by grind only)) final

theorem short_mono {a b : Nat} (h : a≤b) : shortCube a ≤ shortCube b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (short_step _)

theorem five_cut (he : ∀ i,(e i).natAbs ≤ 1) (ha : Cone e A)
    (hy : ∀ i,(y i).natAbs ≤ 5) (len : rs.length=A.length+2)
    (cap : A.length≤5) : (minor (e::y::A) rs).natAbs ≤ 1040 :=
  cone_bound he ha hy len (u:=160) (v:=48)
    (short_mono (Nat.add_le_add_right cap 1)) (short_mono cap) (by decide)

theorem four_cut (he : ∀ i,(e i).natAbs ≤ 1) (ha : Cone e A)
    (hy : ∀ i,(y i).natAbs ≤ 4) (len : rs.length=A.length+2)
    (cap : A.length≤4) : (minor (e::y::A) rs).natAbs ≤ 256 :=
  cone_bound he ha hy len (u:=48) (v:=16)
    (short_mono (Nat.add_le_add_right cap 1)) (short_mono cap) (by decide)

end Breakpoint.Tight
