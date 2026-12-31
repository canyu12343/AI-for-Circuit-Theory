import FsVolume

/- Determinants of size at most five with entries of magnitude at most one.
   Pairing the first two columns avoids both an enumeration of matrices
   and a library for inner products. -/
namespace FiniteShift.Tiny
open Breakpoint
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 900000
variable {I : Type} {x y : Vec I} {A : List (Vec I)} {rs : List I}
    {m : Form I} {u : Nat}

def area (x y : Vec I) (i j : I) := x i*y j-y i*x j

def fan (x y : Vec I) (i : I) : List I → Nat
  | [] => 0
  | j::r => (area x y i j).natAbs + fan x y i r

def pairs (x y : Vec I) : List I → Nat
  | [] => 0
  | i::r => fan x y i r+pairs x y r

def corr (x y : Vec I) : List I → Int
  | [] => 0
  | i::r => x i*y i + corr x y r

theorem one_area (a b c d : Int) (ha : a.natAbs≤1) (hb : b.natAbs≤1)
    (hc : c.natAbs≤1) (hd : d.natAbs≤1) :
    ((a*d-b*c).natAbs:Int) + (a*b)*(c*d) ≤ 1 := by
  have three (x : Int) (hx : x.natAbs≤1) : x= -1 ∨ x=0 ∨ x=1 := by omega
  rcases three a ha with rfl|rfl|rfl <;> rcases three b hb with rfl|rfl|rfl <;>
    rcases three c hc with rfl|rfl|rfl <;> rcases three d hd with rfl|rfl|rfl <;> decide

theorem fan_bound (hx : ∀ i,(x i).natAbs≤1) (hy : ∀ i,(y i).natAbs≤1)
    (i : I) (r : List I) :
    (fan x y i r:Int) + (x i*y i)*corr x y r ≤ r.length := by
  induction r with
  | nil => simp [fan,corr]
  | cons j r ih =>
    have := one_area _ _ _ _ (hx i) (hy i) (hx j) (hy j)
    simp only [fan,area,corr,List.length_cons,Int.natCast_add,Int.mul_add]
    omega

theorem pairs_sq (hx : ∀ i,(x i).natAbs≤1) (hy : ∀ i,(y i).natAbs≤1)
    (r : List I) :
    2*(pairs x y r:Int)+(corr x y r)^2 ≤ (r.length:Int)^2 := by
  induction r with
  | nil => simp [pairs,corr]
  | cons i r ih =>
    have t:=fan_bound hx hy i r
    have u : (x i*y i)^2≤1 := by
      have w : (x i*y i).natAbs≤1 := by
        rw [Int.natAbs_mul];exact Nat.mul_le_mul (hx i) (hy i)
      have l : x i*y i= -1 ∨ x i*y i=0 ∨ x i*y i=1 := by omega
      rcases l with e|e|e <;> rw [e] <;> decide
    simp only [pairs,corr,List.length_cons,Int.natCast_add,Int.natCast_one]
    grind

theorem pairs_bound (hx : ∀ i,(x i).natAbs≤1) (hy : ∀ i,(y i).natAbs≤1)
    (r : List I) : pairs x y r ≤ r.length^2/2 := by
  have h:=pairs_sq hx hy r
  have s : 0 ≤ (corr x y r)^2 := by
    rw [Int.pow_succ,Int.pow_one]
    by_cases e:0≤corr x y r
    · exact Int.mul_nonneg e e
    rw [←Int.neg_mul_neg (corr x y r) (corr x y r)]
    exact Int.mul_nonneg (by omega) (by omega)
  rw [←Int.natCast_pow] at h
  omega

theorem ext_area (x y : Vec I) (m : Form I) (i : I) (r : List I) :
    ext x (ext y m) (i::r) =
      ext (area x y i) m r + ext x (ext y (fun t=>m (i::t))) r := by
  have e : area x y i=(fun j=>x i*y j-y i*x j) := rfl
  have h : ext (fun j=>y i*x j) m r=y i*ext x m r := by
    simpa [ext_left_zero] using ext_first x (fun _=>0) m (y i) r
  rw [ext,e,ext_first,h]
  simp only [ext]
  rw [ext_linear]
  grind

theorem ext_fan (x y : Vec I) (i : I) (r : List I)
    (hm : ∀ t : List I,t.length+1=r.length → (m t).natAbs≤u) :
    (ext (area x y i) m r).natAbs≤fan x y i r*u := by
  induction r generalizing m with
  | nil => simp [ext,fan]
  | cons j r ih =>
    rw [ext,fan,Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) ?_
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hm _ rfl))
      (ih (m:=fun t=>m (j::t)) (fun t h=>hm _ (by simp [h])))

theorem ext_pairs (x y : Vec I) (r : List I)
    (hm : ∀ t : List I,t.length+2=r.length → (m t).natAbs≤u) :
    (ext x (ext y m) r).natAbs≤pairs x y r*u := by
  induction r generalizing m with
  | nil => simp [ext,pairs]
  | cons i r ih =>
    rw [ext_area,pairs,Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    exact Nat.add_le_add (ext_fan _ _ _ _ (fun t h=>hm _ (by simp [←h])))
      (ih (m:=fun t=>m (i::t)) (fun t h=>hm _ (by simp [h])))


def cap : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => ((n+2)^2/2)*cap n

theorem cap_small {k n : Nat} (hk : k≤5) (hn : n≤k) : cap n ≤ cap k := by
  have h : ∀ a b : Fin 6, a.val≤b.val → cap a.val≤cap b.val := by decide
  exact h ⟨n,by omega⟩ ⟨k,by omega⟩ hn

theorem unit_bound {A : List (Vec I)} {rs : List I} (small : ∀ x∈A, ∀ i,(x i).natAbs≤1)
    (len : rs.length=A.length) : (minor A rs).natAbs≤cap A.length := by
  match A with
  | [] => cases rs <;> simp [minor,cap]
  | [x] =>
    rw [minor,show cap [x].length=1 by rfl]
    refine Nat.le_trans (bound (minor []) rs 1 1 (small _ List.mem_cons_self) ?_) ?_
    · intro t _
      cases t <;> simp [minor]
    rw [len]
    exact Nat.le_refl 1
  | x::y::B =>
    have hx:=small x List.mem_cons_self
    have hy:=small y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hb : ∀ x∈B, ∀ i,(x i).natAbs≤1 :=
      fun t m=>small _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    have le : rs.length=B.length+2 := len
    rw [minor,minor,List.length_cons,List.length_cons,cap,←le]
    refine Nat.le_trans (ext_pairs x y rs ?_) (Nat.mul_le_mul_right _ (pairs_bound hx hy rs))
    intro t v
    exact unit_bound hb (by omega)
termination_by A.length

theorem prime43 (small : ∀ x∈A,∀ i,(x i).natAbs≤1)
    (len : rs.length=A.length) (cols : A.length≤5) (nz : minor A rs≠0) :
    minor A rs%43≠0 := by
  have u:=unit_bound small len
  have v:=Nat.le_trans u (cap_small (Nat.le_refl 5) cols)
  rw [show cap 5=48 by decide] at v
  intro h
  by_cases e:A.length=5
  · have odd : minor A rs%2≠0 := by omega
    have :=Volume.odd_five small odd (len.trans e) e
    omega
  have w:=Nat.le_trans u (cap_small (show 4≤5 by decide) (show A.length≤4 by omega))
  rw [show cap 4=16 by decide] at w
  omega

def squareBound (k : Nat) : Int := ((k+1:Nat):Int)^(k+1)

def Room (k L N : Nat) := 0<N ∧ squareBound k*(L:Int)^2<(N:Int)^2

theorem room {k L N m : Nat} (h : m<N)
    (cert : squareBound k*(L:Int)^2<((m+1:Nat):Int)^2) : Room k L N := by
  have w : ((m+1:Nat):Int)≤(N:Int):=by omega
  have e := Int.mul_le_mul_of_nonneg_right w (by omega : (0:Int)≤↑(m+1:Nat))
  have f := Int.mul_le_mul_of_nonneg_left w (by omega : (0:Int)≤↑N)
  refine ⟨by omega,Int.lt_of_lt_of_le cert ?_⟩
  rw [Int.pow_succ,Int.pow_one,Int.pow_succ,Int.pow_one]
  exact Int.le_trans e f

theorem fits {k L N : Nat} (small : ∀ x∈A,∀ i,(x i).natAbs≤1)
    (len : rs.length=A.length+1) (cols : A.length≤k) (hk : k≤5)
    (rhs : ∀ i,(x i).natAbs≤L) (large : Room k L N) :
    (ext x (minor A) rs).natAbs<N := by
  have mono : ∀ a b : Fin 6, a.val≤b.val → squareBound a.val≤squareBound b.val := by decide
  have h:=mono ⟨A.length,by omega⟩ ⟨k,by omega⟩ cols
  have e:=Volume.extended small rhs len
  rw [len] at e
  have t:=Int.le_trans e (Int.mul_le_mul_of_nonneg_right h (Volume.nonneg _))
  have u:=Int.lt_of_le_of_lt t large.2
  by_cases l:(ext x (minor A) rs).natAbs<N
  · exact l
  have f (z : Int) (hz : (N:Int)≤z) : (N:Int)^2≤z^2 := by
    rw [Int.pow_succ,Int.pow_one,Int.pow_succ,Int.pow_one]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hz (by omega))
      (Int.mul_le_mul_of_nonneg_left hz (by omega))
  by_cases p:0≤ext x (minor A) rs
  · have :=f (ext x (minor A) rs) (by omega);omega
  have := f (-ext x (minor A) rs) (by omega)
  rw [show (-ext x (minor A) rs)^2=(ext x (minor A) rs)^2 by grind only] at this
  omega

/-- A single system before eliminating any private coordinate. -/
theorem unit_slope (A : List (Vec I)) (b c : Vec I) (k N H : Nat)
    (length : A.length≤k) (hk : k≤5)
    (small : ∀ x∈A, ∀ i,(x i).natAbs≤1) (rhs : ∀ i,(b i).natAbs≤H)
    (large : Room k H N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤cap k ∧ q%43≠0 ∧ Span A (fun i => q*c i) := by
  obtain ⟨B,rs,h,l,non,ann⟩ := select_minor A
  have u:=Nat.le_trans ((minor_unique non).length_le_of_subset h) length
  have sm:∀ x∈B, ∀ i,(x i).natAbs≤1 := fun x hx => small x (h hx)
  have smallB : ∀ t : List I,t.length=B.length → (minor B t).natAbs≤cap k :=
    fun t d=>Nat.le_trans (unit_bound sm d) (cap_small hk u)
  refine ⟨minor B rs,non,smallB _ l,prime43 sm l (Nat.le_trans u hk) non,?_⟩
  have z:∀ i, minor (c::B) (i::rs) = 0 := by
    intro i
    have f:=sol.kills (ann i)
    rw [minor,ext_first] at f
    have v:=fits (rs:=i::rs) sm (by simp [l]) u hk rhs large
    have e : (N:Int)*ext c (minor B) (i::rs) = ext b (minor B) (i::rs) := by omega
    have z' : ext b (minor B) (i::rs)=0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=N) ⟨_,e.symm⟩ (by omega)
    rw [z'] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (by have :=large.1;omega)
  have s := ext_span (m:=fun i t => minor B (i::t)) (minor_span h) c rs
  have e : (fun i => minor B rs*c i) = (fun i => ext c (fun t => minor B (i::t)) rs) := by
    funext i
    have p:=z i
    rw [minor,ext] at p
    rw [Int.mul_comm]
    omega
  rw [e]
  exact s

#print axioms unit_bound
#print axioms prime43
#print axioms unit_slope
end FiniteShift.Tiny
