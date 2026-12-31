import CyclicTightSign

/-!
Laplace expansion for three sign columns. After normalizing each row
there are four possible patterns. Only triples of distinct patterns
can contribute, each with coefficient of magnitude four.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
variable {I : Type} {rs : List I} {A : List (Vec I)} {x y z : Vec I}

theorem weight_sub {t : List I} (x : Vec I) (h : t.Sublist rs) :
    weight x t ≤ weight x rs := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [weight]; omega
  | cons_cons _ _ ih => rw [weight,weight]; omega

theorem ext_sub {m : Form I} {v : Nat} (x : Vec I)
    (h : ∀ t : List I, t.Sublist rs → t.length+1=rs.length → (m t).natAbs ≤ v) :
    (ext x m rs).natAbs ≤ weight x rs * v := by
  induction rs generalizing m with
  | nil => simp [ext,weight]
  | cons i t ih =>
    rw [ext,weight,Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (h t ((List.Sublist.refl t).cons i) rfl)
    exact ih (m:=fun s => m (i::s)) (fun s a b => h _ (a.cons_cons i) (by simp [b]))

theorem signs_small (h : Signs A) (len : rs.length=A.length) :
    (minor A rs).natAbs ≤ cube A.length := by
  let B := A.map (fun x => (x,1))
  have b : cubeCols B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    refine ⟨Nat.zero_lt_one,?_⟩
    intro i
    have := h x hx i
    dsimp only
    omega
  have t := cube_minor b (show rs.length=B.length by simp [B,len])
  have p : product B=1 := by
    unfold B product
    clear t b h len
    induction A with
    | nil => rfl
    | cons x A ih =>
      simp only [List.map_cons,List.prod_cons,Nat.one_mul]
      apply ih
  rw [p] at t
  simpa [B,Function.comp_def] using t

private theorem triple_raw (h : Signs A) (len : rs.length=A.length+3)
    (x y z : Vec I) :
    (minor (x::y::z::A) rs).natAbs ≤ weight x rs * (weight y rs * (weight z rs * cube A.length)) := by
  apply ext_sub x
  intro t a b
  refine Nat.le_trans (ext_sub y (rs:=t) ?_) (Nat.mul_le_mul_right _ (weight_sub _ a))
  intro u c d
  refine Nat.le_trans (ext_sub z (rs:=u) ?_) (Nat.mul_le_mul_right _ (weight_sub _ (c.trans a)))
  intro v _ e
  exact signs_small h (by omega)

private theorem first_add (A : List (Vec I)) (a b : Vec I) (rs : List I) :
    minor ((fun i => a i + b i)::A) rs = minor (a::A) rs + minor (b::A) rs :=
  minor_add [] A a b rs

private theorem second_add (A : List (Vec I)) (x a b : Vec I) (rs : List I) :
    minor (x::(fun i => a i + b i)::A) rs = minor (x::a::A) rs + minor (x::b::A) rs :=
  minor_add [x] A a b rs

private theorem third_add (A : List (Vec I)) (x y a b : Vec I) (rs : List I) :
    minor (x::y::(fun i => a i + b i)::A) rs = minor (x::y::a::A) rs + minor (x::y::b::A) rs :=
  minor_add [x,y] A a b rs

private theorem third_zero (A : List (Vec I)) (a b : Vec I) (rs : List I) :
    minor (a::b::b::A) rs = 0 :=
  ext_null _ _ (fun _ => duplicate List.mem_cons_self _) _

private theorem split_three (A : List (Vec I)) (rs : List I) (p q w : Vec I) :
    minor ((fun i => p i + q i)::(fun i => p i - q i)::
      (fun i => 2*w i + (-1)*(p i+q i))::A) rs = -4*minor (p::q::w::A) rs := by
  let u := fun i => p i + q i
  let v := fun i => p i - q i
  have e := minor_mix [u,v] A w u 2 (-1) rs
  simp only [List.cons_append,List.nil_append] at e
  rw [duplicate (x:=u) (A:=v::u::A) (by simp)] at e
  have k := minor_sub [u] (w::A) p q rs
  simp only [List.cons_append,List.nil_append] at k
  change minor (u::v::w::A) rs = _ at k
  rw [k] at e
  change minor (u::v::(fun i => 2*w i + (-1)*u i)::A) rs = _
  rw [e]
  unfold u
  rw [first_add,first_add,duplicate (x:=p) (A:=p::w::A) List.mem_cons_self,
      duplicate (x:=q) (A:=q::w::A) List.mem_cons_self]
  have t : minor (q::p::w::A) rs = -minor (p::q::w::A) rs := ext_swap q p _ _
  omega

private theorem expand_three (A : List (Vec I)) (rs : List I) (a b c d : Vec I) :
    minor ((fun i => (a i + b i) + (c i + d i))::
      (fun i => (a i + b i) - (c i + d i))::
      (fun i => 2*(a i+c i) + (-1)*((a i+b i)+(c i+d i)))::A) rs =
    -4*(minor (a::d::c::A) rs + minor (b::c::a::A) rs +
        minor (b::d::a::A) rs + minor (b::d::c::A) rs) := by
  rw [split_three A rs (fun i => a i+b i) (fun i => c i+d i) (fun i => a i+c i)]
  simp only [first_add,second_add,third_add]
  rw [duplicate (x:=a) (A:=c::a::A) (by simp),third_zero,
      duplicate (x:=a) (A:=d::a::A) (by simp),third_zero]
  omega

def triCount (a b c d : Nat) := a*b*c + a*b*d + a*c*d + b*c*d

theorem triple_estimate (h : Signs A) (len : rs.length=A.length+3)
    (a b c d : Vec I)
    (hx : x = fun i => (a i + b i) + (c i + d i))
    (hy : y = fun i => (a i + b i) - (c i + d i))
    (hz : z = fun i => 2*(a i+c i) + (-1)*((a i+b i)+(c i+d i))) :
    (minor (x::y::z::A) rs).natAbs ≤
      4*triCount (weight a rs) (weight b rs) (weight c rs) (weight d rs)*cube A.length := by
  rw [hx,hy,hz,expand_three,Int.natAbs_mul,show (-4:Int).natAbs=4 from rfl,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have e := Nat.le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (Nat.le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add (triple_raw h len a d c) (triple_raw h len b c a)))
      (triple_raw h len b d a))) (triple_raw h len b d c))
  exact Nat.le_trans e (Nat.le_of_eq (by unfold triCount; grind only))

end Breakpoint.Tight
