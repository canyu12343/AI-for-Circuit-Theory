import Std

/- Alternating minors of unbounded families of integer equations.
   There is no externally supplied rank, matrix inverse or minor bound. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 600000

abbrev Vec (I : Type) := I → Int
abbrev Form (I : Type) := List I → Int
variable {I : Type} {x y : Vec I} {A B : List (Vec I)} {rs : List I}

def ext (x : Vec I) (m : Form I) : Form I
  | [] => 0
  | i::is => x i * m is - ext x (fun s => m (i::s)) is

def minor : List (Vec I) → Form I
  | [] => fun r => if r.isEmpty then 1 else 0
  | c :: cs => ext c (minor cs)

theorem ext_linear (x : Vec I) (m n : Form I) (a : Int) (rs : List I) :
    ext x (fun s => a*m s - n s) rs = a*ext x m rs - ext x n rs := by
  induction rs generalizing m n with
  | nil => simp [ext]
  | cons i rs ih =>
    simp only [ext]
    rw [ih (fun t => m (i::t)) (fun t => n (i::t))]
    grind

theorem ext_first (x y : Vec I) (m : Form I) (a : Int) (rs : List I) :
    ext (fun t => a*x t-y t) m rs = a*ext x m rs - ext y m rs := by
  induction rs generalizing m with
  | nil => simp [ext]
  | cons i rs ih => simp only [ext,ih];grind

theorem ext_swap (x y : Vec I) (m : Form I) (rs : List I) :
    ext x (ext y m) rs = -ext y (ext x m) rs := by
  induction rs generalizing m with
  | nil => simp [ext]
  | cons i rs ih =>
    simp only [ext]
    rw [ext_linear,ext_linear,ih (fun t => m (i::t))]
    grind

theorem ext_null (x : Vec I) (m : Form I) (z : ∀ t, m t=0) (rs : List I) :
    ext x m rs = 0 := by
  induction rs generalizing m with
  | nil => rfl
  | cons i rs ih =>
    simp only [ext,z]
    rw [ih (fun _ => 0) (fun _ => rfl)]
    simp

theorem duplicate (hx : x∈A) (rs : List I) : minor (x::A) rs=0 := by
  induction A generalizing rs with
  | nil => cases hx
  | cons y A ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst y
      simp only [minor]
      have := ext_swap x x (minor A) rs
      omega
    simp only [minor]
    rw [ext_swap, ext_null y (ext x (minor A)) (ih e)]
    rfl

theorem minor_unique (ne : minor A rs ≠ 0) : A.Nodup := by
  induction A generalizing rs with
  | nil => exact List.nodup_nil
  | cons x A ih =>
    refine List.nodup_cons.mpr ⟨fun h => ne (duplicate h _),?_⟩
    by_cases h:A.Nodup
    · exact h
    have z : ∀ t, minor A t = 0 := fun t => Classical.byContradiction fun a => h (ih a)
    exact (ne (ext_null x (minor A) z rs)).elim

def size : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*2*size n

theorem size_mono {a b : Nat} (h : a ≤ b) : size a ≤ size b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    refine Nat.le_trans ih ?_
    rw [size]
    exact Nat.le_mul_of_pos_left _ (by omega)

theorem bound (m : Form I) (rs : List I) (u v : Nat) (hx : ∀ i,(x i).natAbs ≤ u)
    (hm : ∀ t : List I, t.length+1=rs.length → (m t).natAbs ≤ v) :
    (ext x m rs).natAbs ≤ rs.length*u*v := by
  induction rs generalizing m with
  | nil => simp [ext]
  | cons i rs ih =>
    rw [ext]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) ?_
    rw [Int.natAbs_mul, List.length_cons, Nat.succ_mul, Nat.add_mul, Nat.add_comm (rs.length*u*v)]
    exact Nat.add_le_add (Nat.mul_le_mul (hx i) (hm rs rfl))
      (ih (fun s => m (i::s)) (fun s h => hm _ (by simp [h])))

theorem minor_bound (small : ∀ x∈A, ∀ i,(x i).natAbs ≤ 2)
    (len : rs.length=A.length) : (minor A rs).natAbs ≤ size A.length := by
  induction A generalizing rs with
  | nil => cases rs <;> simp [minor,size]
  | cons x A ih =>
    rw [minor,List.length_cons,size]
    rw [← (show rs.length=A.length+1 from len)]
    exact bound _ _ _ _ (small _ List.mem_cons_self)
      (fun t ht => ih (fun y e => small _ (List.mem_cons_of_mem _ e)) (by simp only [List.length_cons] at len;omega))

inductive Span (A : List (Vec I)) : Vec I → Prop
  | zero : Span A (fun _ => 0)
  | one {x : Vec I} (m : x∈A) : Span A x
  | sub {x y : Vec I} (hx : Span A x) (hy : Span A y) : Span A (fun i => x i - y i)
  | mul (a : Int) {x : Vec I} (hx : Span A x) : Span A (fun i => a * x i)

theorem Span.add (hx : Span A x) (hy : Span A y) : Span A (fun i => x i+y i) := by
  simpa [Int.sub_neg] using hx.sub (hy.mul (-1))

theorem ext_span {m : I → Form I} (h : ∀ t,Span A (fun i => m i t))
    (x : Vec I) (rs : List I) : Span A (fun i => ext x (m i) rs) := by
  induction rs generalizing m with
  | nil => exact .zero
  | cons y rs ih =>
    simp only [ext]
    exact .sub (.mul (x y) (h rs)) (ih (m:= fun i t => m i (y::t)) (fun t => h (y::t)))

theorem minor_span (ss : B⊆A) (rs : List I) :
    Span A (fun i => minor B (i::rs)) := by
  induction B generalizing rs with
  | nil => exact .zero
  | cons c B ih =>
    simp only [minor,ext]
    have hc : c∈A := ss List.mem_cons_self
    have p : Span A (fun i => c i * minor B rs) := by
      simpa [Int.mul_comm] using Span.mul (minor B rs) (.one hc : Span A c)
    refine .sub p ?_
    apply ext_span (m:=fun i s => minor B (i::s))
    intro t
    exact ih (fun _ h => ss (List.mem_cons_of_mem _ h)) t

theorem ext_left_zero (m : Form I) (rs : List I) : ext (fun _ => 0) m rs = 0 := by
  have z:=ext_first (fun _ : I => 0) (fun _ => 0) m 1 rs
  simpa only [Int.one_mul,Int.sub_zero,Int.sub_self] using z

theorem Span.kills (h : Span A x) (z : ∀ y∈A, minor (y::B) rs=0) :
    minor (x::B) rs=0 := by
  induction h with
  | one h => exact z _ h
  | zero => exact ext_left_zero _ _
  | @sub u v _ _ hu hv =>
    have s := ext_first u v (minor B) 1 rs
    simp only [minor] at hu hv ⊢
    simpa [hu,hv] using s
  | @mul a u _ hu =>
    have s:=ext_first u (fun _ => 0) (minor B) a rs
    simp only [minor] at hu ⊢
    simpa [hu,ext_left_zero] using s

theorem achieve (P : Nat→Prop) (b : Nat) (h : P 0) :
    ∃ n, n≤b ∧ P n ∧ (∀ j, P j → j≤b → j≤n) := by
  induction b with
  | zero => exact ⟨0, Nat.le_refl _,h,fun _ _ u => u⟩
  | succ b ih =>
    by_cases u:P (b+1)
    · exact ⟨_, Nat.le_refl _,u,fun _ _ e => e⟩
    obtain ⟨n,a,t,m⟩ := ih
    refine ⟨n,by omega,t,?_⟩
    intro j e d
    have l : j≠b+1 := by rintro rfl;contradiction
    exact m j e (by omega)

theorem select_minor (A : List (Vec I)) :
    ∃ (B : List (Vec I)) (rs : List I), B⊆A ∧ rs.length=B.length ∧
    minor B rs ≠ 0 ∧ ∀ i x, x∈A → minor (x::B) (i::rs) = 0 := by
  let P := fun n => ∃ (B : List (Vec I)) (rs : List I), B⊆A ∧ rs.length=n ∧
                                      B.length=n ∧ minor B rs ≠ 0
  have emp : P 0 := ⟨[],[],by simp,rfl,rfl,by simp [minor]⟩
  obtain ⟨n,_,⟨B,rs,sub,rows,cols,ne⟩,maxi⟩:=achieve P A.length emp
  refine ⟨B,rs,sub,rows.trans cols.symm,ne,?_⟩
  intro i x e
  apply Classical.byContradiction
  intro v
  have ss : x::B ⊆ A := List.cons_subset.mpr ⟨e,sub⟩
  have l:=(minor_unique v).length_le_of_subset ss
  have a:=maxi _ ⟨x::B,i::rs,ss,by simp [rows,cols],rfl,v⟩ l
  simp only [List.length_cons] at a
  omega

/-- A bounded solvable integer instance above the uniform threshold
    has a slope vector with common nonzero denominator q. -/
theorem slope (A : List (Vec I)) (b c : Vec I) (k N H : Nat) (length : A.length≤k)
    (small : ∀ x∈A, ∀ i,(x i).natAbs≤2) (rhs : ∀ i,(b i).natAbs≤H)
    (large : (k+1)*H*size k<N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤size k ∧ Span A (fun i => q*c i) := by
  obtain ⟨B,rs,h,l,non,ann⟩ := select_minor A
  have r:=(minor_unique non).length_le_of_subset h
  have u:=Nat.le_trans r length
  have sm:∀ x∈B, ∀ i,(x i).natAbs≤2 := fun x hx => small x (h hx)
  refine ⟨minor B rs,non,Nat.le_trans (minor_bound sm l) (size_mono u),?_⟩
  have z:∀ i, minor (c::B) (i::rs) = 0 := by
    intro i
    have f:=sol.kills (ann i)
    rw [minor,ext_first] at f
    have w: (ext b (minor B) (i::rs)).natAbs ≤ (i::rs).length*H*size B.length :=
      bound _ _ _ _ rhs (fun t e => minor_bound sm (by simp only [List.length_cons] at e;omega))
    have v := Nat.le_trans w (Nat.mul_le_mul (Nat.mul_le_mul_right H
               (show (i::rs).length≤k+1 by simp only [List.length_cons];omega)) (size_mono u))
    have e : (N:Int)*ext c (minor B) (i::rs) = ext b (minor B) (i::rs) := by omega
    have z' : ext b (minor B) (i::rs)=0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=N) ⟨_,e.symm⟩ (by omega)
    rw [z'] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (by omega)
  have s := ext_span (m:=fun i t => minor B (i::t)) (minor_span h) c rs
  have e : (fun i => minor B rs*c i) = (fun i => ext c (fun t => minor B (i::t)) rs) := by
    funext i
    have p:=z i
    rw [minor,ext] at p
    rw [Int.mul_comm]
    omega
  rw [e]
  exact s

#print axioms slope
end Breakpoint
