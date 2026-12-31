import CyclicTightSix

/-!
For entries in [-a,2a], separate the rank-one offset from the
centred cube. One extra row and column handle the positive endpoint.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000
variable {I J K : Type} {rs : List I} {A : List (Col I)}

def ones : Vec I := fun _ => 1

def move (p : Int) (x : Col I) : Vec I := fun i => 2*x.1 i + p*x.2

theorem strip (f : K → Vec I) (g : K → Int) (A : List K) :
    minor (ones :: A.map (fun x i => f x i + g x)) =
    minor (ones :: A.map f) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    funext t
    simp only [List.map_cons,minor]
    rw [ext_swap,ext_swap ones (f x)]
    simp only [minor] at ih
    rw [ih]
    have add : (fun i => f x i + g x) = (fun i => 1*f x i + g x*ones i) := by
      funext i
      simp [ones]
    rw [add,ext_mix]
    have z : ext ones (ext ones (minor (A.map f))) t = 0 := by
      have := ext_swap ones ones (minor (A.map f)) t
      omega
    rw [z]
    simp

theorem unchanged (A : List (Col I)) (p : Int) :
    minor (ones :: A.map (move p)) = minor (ones :: A.map (move 0)) := by
  have h := strip (move 0) (fun x => p*x.2) A
  simp only [move,Int.zero_mul,Int.add_zero] at h
  exact h

theorem centre (A : List (Col I)) (rs : List I) :
    minor (A.map (move 0)) rs = (2:Int)^A.length * minor (A.map Prod.fst) rs := by
  induction A generalizing rs with
  | nil => simp
  | cons x A ih =>
    simp only [List.map_cons,minor,List.length_cons]
    have f : move 0 x = fun i => 2*x.1 i + 0*x.1 i := by funext i; simp [move]
    have g : minor (A.map (move 0)) = fun t =>
        (2:Int)^A.length * minor (A.map Prod.fst) t + 0*minor (A.map Prod.fst) t := by
      funext t
      simp [ih]
    rw [f,ext_mix,g,ext_inner,Int.pow_succ]
    grind only

theorem interpolate (A : List (Col I)) (rs : List I) :
    3*minor (A.map (move 0)) rs =
    2*minor (A.map (move (-1))) rs + minor (A.map (move 2)) rs := by
  induction A generalizing rs with
  | nil => simp; grind only
  | cons x A ih =>
    have h (p : Int) :
        minor ((x::A).map (move p)) rs =
        2*ext x.1 (minor (A.map (move p))) rs +
          (p*x.2)*minor (ones :: A.map (move 0)) rs := by
      rw [← unchanged A p,List.map_cons,minor,minor]
      have e : move p x = fun i => 2*x.1 i + (p*x.2)*ones i := by funext i; simp [move,ones]
      rw [e,ext_mix]
    have eq : (fun s => 3*minor (A.map (move 0)) s + 0*minor (A.map (move 0)) s) =
          (fun s => 2*minor (A.map (move (-1))) s + 1*minor (A.map (move 2)) s) := by
      funext s
      simpa using ih s
    have t := congrArg (fun u => ext x.1 u rs) eq
    rw [ext_inner,ext_inner] at t
    rw [h,h,h]
    grind only

theorem ext_map (f : I → J) (x : Vec J) (m : Form J) (rs : List I) :
    ext x m (rs.map f) = ext (fun i => x (f i)) (fun t => m (t.map f)) rs := by
  induction rs generalizing m with
  | nil => rfl
  | cons i t ih =>
    simp only [List.map_cons,ext]
    rw [ih (fun s => m (f i::s))]

theorem minor_map (f : I → J) (B : List (Vec J)) (rs : List I) :
    minor B (rs.map f) = minor (B.map (fun x i => x (f i))) rs := by
  induction B generalizing rs with
  | nil => cases rs <;> rfl
  | cons x B ih =>
    rw [List.map_cons,minor,minor,ext_map]
    simp only [ih]

theorem vanished (i : I) (B : List (Vec I)) (h : ∀ x∈B, x i=0) (t : List I) :
    minor B (i::t) = 0 := by
  induction B generalizing t with
  | nil => rfl
  | cons x B ih =>
    rw [minor,ext,h x List.mem_cons_self,Int.zero_mul]
    rw [ext_null _ _ (ih (fun y m => h y (List.mem_cons_of_mem _ m)))]
    rfl

def extra (x : Col I) : Vec (Option I)
  | none => -3*x.2
  | some i => move (-1) x i

theorem border (A : List (Col I)) (rs : List I) :
    minor (ones :: A.map extra) (none :: rs.map some) = minor (A.map (move 2)) rs := by
  rw [← strip extra (fun x => 3*x.2) A]
  let B := A.map (fun x i => extra x i + 3*x.2)
  have z : ∀ x∈B, x none = 0 := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    simp [extra]
    grind only
  have bm : B.map (fun x i => x (some i)) = A.map (move 2) := by
    unfold B
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    funext i
    simp only [Function.comp_apply,extra,move]
    grind only
  change minor (ones :: B) (none :: rs.map some) = _
  rw [minor,ext,ext_null _ _ (vanished none B z),minor_map,bm]
  simp [ones]

def boxCols (A : List (Col I)) :=
  ∀ x ∈ A, 0 < x.2 ∧ ∀ i, -(x.2:Int) ≤ x.1 i ∧ x.1 i ≤ 2*(x.2:Int)

theorem scaled (f : Col I → Vec J) (A : List (Col I)) :
    product (A.map (fun x => (f x,3*x.2))) = 3^A.length * product A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    unfold product at *
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ,ih]
    grind only

private theorem cube_left (h : boxCols A) (len : rs.length=A.length) :
    (minor (A.map (move (-1))) rs).natAbs ≤ cube A.length * (3^A.length * product A) := by
  let B := A.map (fun x => (move (-1) x,3*x.2))
  have good : cubeCols B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b⟩ := h y hy
    refine ⟨by dsimp; omega, ?_⟩
    intro i
    have := b i
    dsimp [move]
    omega
  have e := cube_minor good (show rs.length=B.length by simp [B,len])
  rw [show product B = _ from scaled (move (-1)) A] at e
  simpa only [B,List.map_map,List.length_map,Function.comp_def] using e

private theorem cube_right (h : boxCols A) (len : rs.length=A.length) :
    (minor (A.map (move 2)) rs).natAbs ≤ shortCube (A.length+1) * (3^A.length * product A) := by
  let B := (ones,1) :: A.map (fun x => (extra x,3*x.2))
  have good : cubeCols B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · simp [ones]
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp tail
    obtain ⟨a,b⟩ := h y hy
    refine ⟨by dsimp; omega, ?_⟩
    intro i
    cases i with
    | none => dsimp [extra]; omega
    | some i =>
      have := b i
      dsimp [extra,move]
      omega
  have e := short_minor good (show (none::rs.map some).length=B.length by simp [B,len])
  have prod : product B = 3^A.length * product A := by
    unfold B
    rw [← scaled extra A]
    simp only [product,List.map_cons,List.prod_cons,Nat.one_mul]
  rw [prod] at e
  rw [← border]
  simpa only [B,List.map_cons,List.map_map,List.length_map,List.length_cons,Function.comp_def] using e

def numerator (n : Nat) := (2*cube n + shortCube (n+1))*3^n
def denominator (n : Nat) := 3*2^n
def box (n : Nat) := (numerator n - 1) / denominator n + 1

theorem den_pos (n : Nat) : 0 < denominator n :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem num_pos (n : Nat) : 0 < numerator n := by
  have : 1 ≤ cube n := cube_mono (Nat.zero_le _)
  exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))

theorem box_cap (n : Nat) : numerator n ≤ box n * denominator n := by
  unfold box
  have e := Nat.div_lt_iff_lt_mul (k:=denominator n) (x:=numerator n - 1)
    (y:=(numerator n - 1)/denominator n + 1)
  have h := (e (den_pos n)).mp (Nat.lt_succ_self _)
  omega

theorem box_le {n y : Nat} (h : numerator n ≤ y * denominator n) : box n ≤ y := by
  unfold box
  apply (Nat.div_lt_iff_lt_mul (den_pos n)).mpr
  have := num_pos n
  omega

theorem box_step (n : Nat) : box n ≤ box (n+1) := by
  apply box_le
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  have u := box_cap (n+1)
  rw [show denominator (n+1) = denominator n * 2 by unfold denominator; rw [Nat.pow_succ,Nat.mul_assoc]] at u
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ u
  unfold numerator
  rw [Nat.pow_succ,Nat.mul_assoc]
  have grow : 2*cube n + shortCube (n+1) ≤ 2*cube (n+1) + shortCube (n+1+1) := by
    have h := cube_step n
    have h' := short_step (n+1)
    omega
  exact Nat.mul_le_mul grow (Nat.mul_le_mul_left _ (by decide))

theorem box_mono {a b : Nat} (h : a ≤ b) : box a ≤ box b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (box_step _)

theorem box_minor (h : boxCols A) (len : rs.length=A.length) :
    (minor (A.map Prod.fst) rs).natAbs ≤ box A.length * product A := by
  have a := cube_left h len
  have b := cube_right h len
  have u := Int.natAbs_add_le (2*minor (A.map (move (-1))) rs) (minor (A.map (move 2)) rs)
  rw [← interpolate,centre,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_pow,show (3:Int).natAbs = 3 from rfl,show (2:Int).natAbs = 2 from rfl] at u
  apply Nat.le_of_mul_le_mul_right _ (den_pos A.length)
  have r : (minor (A.map Prod.fst) rs).natAbs * denominator A.length ≤
      numerator A.length * product A := by
    unfold denominator numerator
    rw [Nat.mul_comm _ (3 * _),Nat.mul_assoc, Nat.mul_assoc (2*cube _ + _),Nat.add_mul]
    rw [Nat.mul_assoc 2]
    exact Nat.le_trans u (Nat.add_le_add (Nat.mul_le_mul_left _ a) b)
  exact Nat.le_trans r (by
    rw [Nat.mul_right_comm (box A.length)]
    exact Nat.mul_le_mul_right _ (box_cap _))

theorem cube_size (n : Nat) : 2^n * cube n ≤ size n := by
  match n with
  | 0 => exact Nat.le_refl _
  | 1 => exact Nat.le_refl _
  | n+2 =>
    have p : 2*((n+2)^2/4) ≤ (n+2)*(n+1) := by
      have x := Nat.div_mul_le_self ((n+2)^2) 4
      have w : (n+2)^2 ≤ 2*((n+2)*(n+1)) := by grind only
      omega
    have t := Nat.mul_le_mul p (cube_size n)
    rw [cube,Nat.pow_succ,Nat.pow_succ,size,size]
    exact Nat.le_trans (Nat.le_of_eq (by
      show 2^n * 2 * 2 * (2 * ((n+2)^2 / 4) * cube n) =
        4 * (2 * ((n+2)^2 / 4) * (2^n * cube n))
      grind only))
      (Nat.le_trans (Nat.mul_le_mul_left 4 t) (Nat.le_of_eq (by grind only)))

private theorem geometric (n : Nat) : (n+3)*3^n ≤ 3*4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have p : (n+1+3)*3 ≤ (n+3)*4 := by omega
    rw [Nat.pow_succ,Nat.pow_succ]
    rw [← Nat.mul_assoc,Nat.mul_right_comm,← Nat.mul_assoc 3]
    refine Nat.le_trans (Nat.mul_le_mul_right _ p) ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ ih

theorem box_size (n : Nat) : box n ≤ size n := by
  apply box_le
  have a := cube_size n
  have b : 2^n * cube (n+1) ≤ (n+1)*size n := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
    have t := cube_size (n+1)
    rw [Nat.pow_succ,size] at t
    rw [Nat.mul_right_comm,Nat.mul_right_comm (n+1)]
    exact t
  have c : (2*cube n + shortCube (n+1))*2^n ≤ (n+3)*size n := by
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_left_comm]
    rw [show (n+3)*size n = 2*size n + (n+1)*size n by grind only]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.le_trans (Nat.mul_le_mul_left _ (short_le _)) b)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos n)
  unfold numerator denominator
  rw [Nat.mul_right_comm (2*cube n+_)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_right_comm (n+3)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (geometric n))
  rw [show 4^n = 2^n * 2^n by rw [← Nat.mul_pow]]
  exact Nat.le_of_eq (by grind only)

theorem first_sizes : [box 0, box 1, box 2, box 3, box 4, box 5] =
    [1, 2, 6, 27, 135, 648] := by decide

end Breakpoint.Tight
