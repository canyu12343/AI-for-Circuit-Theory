import CyclicTightMinor

/-!
The integer cube reduces to its sign vertices. Doubling a column first
makes all entries have the same parity, so it decomposes into sign
columns using only integer arithmetic.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
variable {I : Type} {rs : List I} {A B : List (Vec I)} {x y z : Vec I}

def Sign (x : Vec I) := ∀ i, x i = 1 ∨ x i = -1
def Signs (A : List (Vec I)) := ∀ x∈A, Sign x

theorem minor_mix (A B : List (Vec I)) (x y : Vec I) (a b : Int) (rs : List I) :
    minor (A ++ (fun i => a*x i + b*y i)::B) rs =
      a * minor (A ++ x::B) rs + b * minor (A ++ y::B) rs := by
  induction A generalizing rs with
  | nil => exact ext_mix x y a b (minor B) rs
  | cons t A ih =>
    simp only [List.cons_append,minor]
    rw [show minor (A ++ (fun i => a*x i + b*y i)::B) =
       (fun s => a * minor (A ++ x::B) s + b * minor (A ++ y::B) s) from funext ih]
    exact ext_inner _ _ _ _ _ _

theorem minor_add (A B : List (Vec I)) (x y : Vec I) (rs : List I) :
    minor (A ++ (fun i => x i + y i)::B) rs =
      minor (A ++ x::B) rs + minor (A ++ y::B) rs := by
  simpa only [Int.one_mul] using minor_mix A B x y 1 1 rs

theorem minor_sub (A B : List (Vec I)) (x y : Vec I) (rs : List I) :
    minor (A ++ (fun i => x i - y i)::B) rs =
      minor (A ++ x::B) rs - minor (A ++ y::B) rs := by
  simpa only [Int.one_mul,Int.neg_one_mul,Int.sub_eq_add_neg] using minor_mix A B x y 1 (-1) rs

private theorem sign_decompose (A B : List (Vec I)) (rs : List I) (cap : Nat)
    (mx : ∀ x, Sign x → (minor (A ++ x::B) rs).natAbs ≤ cap) (n : Nat)
    (h : ∀ i, (x i).natAbs ≤ n ∧ x i % 2 = (n:Int) % 2) :
    (minor (A ++ x::B) rs).natAbs ≤ n * cap := by
  induction n generalizing x with
  | zero =>
    have eq : (fun i => x i + x i) = x := by
      funext i
      have := h i
      omega
    have f := minor_add A B x x rs
    rw [eq] at f
    omega
  | succ n ih =>
    let p := fun i => if 0 ≤ x i then (1:Int) else -1
    have sp : Sign p := by intro i; unfold p; split <;> simp
    have hp : ∀ i, (x i-p i).natAbs ≤ n ∧ (x i-p i) % 2 = (n:Int) % 2 := by
      intro i
      have := h i
      unfold p
      split <;> omega
    have t := ih (x:=fun i => x i-p i) hp
    have e : minor (A ++ x::B) rs =
        minor (A ++ (fun i => x i-p i)::B) rs + minor (A ++ p::B) rs := by
      rw [minor_sub]
      omega
    rw [e,Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add t (mx _ sp))

theorem sign_col (A B : List (Vec I)) (rs : List I) (cap : Nat)
    (mx : ∀ x, Sign x → (minor (A ++ x::B) rs).natAbs ≤ cap)
    {n : Nat} (h : ∀ i, (x i).natAbs ≤ n) :
    (minor (A ++ x::B) rs).natAbs ≤ n * cap := by
  have h2 : ∀ i, (2*x i).natAbs ≤ 2*n ∧ 2*x i % 2 = ((2*n:Nat):Int) % 2 := by
    intro i
    have := h i
    omega
  have t := sign_decompose A B rs cap mx (2*n) (x:=fun i => 2*x i) h2
  have f : minor (A ++ (fun i => 2*x i)::B) rs = 2*minor (A ++ x::B) rs := by
    simpa only [Int.zero_mul,Int.add_zero] using minor_mix A B x x 2 0 rs
  rw [f,Int.natAbs_mul,show (2:Int).natAbs=2 from rfl,Nat.mul_assoc] at t
  omega

private theorem sign_cols (C : List (Col I)) (pref : List (Vec I)) (cap : Nat)
    (h : cubeCols C)
    (mx : ∀ A, Signs A → A.length=C.length → (minor (pref++A) rs).natAbs ≤ cap) :
    (minor (pref++C.map Prod.fst) rs).natAbs ≤ cap * product C := by
  induction C generalizing pref with
  | nil => simpa [product] using mx [] (by simp [Signs]) rfl
  | cons x C ih =>
    have sm := (h x List.mem_cons_self).2
    have tail : cubeCols C := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have cap' : ∀ t, Sign t →
        (minor (pref ++ t::C.map Prod.fst) rs).natAbs ≤ cap * product C := by
      intro t st
      have more : ∀ A, Signs A → A.length=C.length →
          (minor ((pref++[t])++A) rs).natAbs ≤ cap := by
        intro A gs len
        simp only [List.append_assoc,List.singleton_append]
        apply mx (t::A) _ (by simp [len])
        intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact st
        exact gs _ m
      simpa using ih _ tail more
    have e := sign_col pref _ rs _ cap' sm
    rw [List.map_cons]
    exact Nat.le_trans e (Nat.le_of_eq (by simp only [product,List.map_cons,List.prod_cons]; grind only))

theorem from_signs {C : List (Col I)} {cap : Nat} (h : cubeCols C)
    (mx : ∀ A, Signs A → A.length=C.length → (minor A rs).natAbs ≤ cap) :
    (minor (C.map Prod.fst) rs).natAbs ≤ cap * product C :=
  sign_cols C [] _ h mx

theorem abs_perm (p : A.Perm B) : (minor A rs).natAbs = (minor B rs).natAbs := by
  have e : ∀ A B : List (Vec I), A.Perm B →
      minor A = minor B ∨ minor A = fun t => -minor B t := by
    intro A B perm
    induction perm with
    | nil => exact .inl rfl
    | @cons x A B _ ih =>
      simp only [minor]
      rcases ih with ih|ih
      · rw [ih]
        exact .inl rfl
      right
      rw [ih]
      funext t
      simpa only [Int.neg_one_mul,Int.zero_mul,Int.add_zero] using
        ext_inner x (minor B) (minor B) (-1) 0 t
    | swap x y C =>
      right
      exact funext (ext_swap y x (minor C))
    | trans _ _ h g =>
      rcases h with h|h <;> rcases g with g|g <;> simp [h,g]
  rcases e A B p with l|l <;> simp [l]

end Breakpoint.Tight
