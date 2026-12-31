import QfMinor

/- An integral proof of Hadamard's inequality for Breakpoint.minor.
   The squared norm of a form is the sum of its squared values on all
   sublists. All estimates are polynomial identities and inequalities. -/
namespace FiniteShift.Volume
open Breakpoint
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {I : Type} {x : Vec I} {m f : Form I} {r : List I} {a b : Int}

def norm (m : Form I) : List I → Int
  | [] => (m [])^2
  | i::r => norm m r + norm (fun t=>m (i::t)) r

def sq (x : Vec I) : List I → Int
  | [] => 0
  | i::r => (x i)^2+sq x r

theorem nonneg (a : Int) : 0≤a^2 := by
  rw [Int.pow_succ,Int.pow_one]
  by_cases e:0≤a
  · exact Int.mul_nonneg e e
  rw [←Int.neg_mul_neg a a]
  exact Int.mul_nonneg (by omega) (by omega)

theorem sq_nonneg (x : Vec I) (r : List I) : 0≤sq x r := by
  induction r with
  | nil => exact Int.le_refl _
  | cons i r ih => exact Int.add_nonneg (nonneg _) ih

theorem norm_nonneg (m : Form I) (r : List I) : 0≤norm m r := by
  induction r generalizing m with
  | nil => exact nonneg _
  | cons i r ih => exact Int.add_nonneg (ih _) (ih _)

theorem norm_le (m : Form I) (r : List I) : (m r)^2≤norm m r := by
  induction r generalizing m with
  | nil => exact Int.le_refl _
  | cons i r ih =>
    have w:=ih (fun t=>m (i::t))
    rw [norm]
    exact Int.le_trans w (Int.le_add_of_nonneg_left (norm_nonneg _ _))

theorem norm_null (r : List I) : norm (fun _=>0) r=0 := by
  induction r <;> simp_all [norm]

theorem norm_rescale (a : Int) (m : Form I) (r : List I) :
    norm (fun t=>a*m t) r=a^2*norm m r := by
  induction r generalizing m with
  | nil => simp only [norm];grind only
  | cons i r ih =>
    simp only [norm]
    rw [ih m,ih (fun t=>m (i::t)),Int.mul_add]

theorem norm_drop (a : Int) (m : Form I) (h : norm f r=0) :
    norm (fun t=>a*m t-f t) r=a^2*norm m r := by
  induction r generalizing m f with
  | nil =>
    rw [norm] at h
    have e : f []=0 := by
      rw [Int.pow_succ,Int.pow_one,Int.mul_eq_zero] at h
      exact h.elim id id
    simp only [norm,e];grind only
  | cons i r ih =>
    rw [norm] at h
    have a0:=norm_nonneg f r
    have b0:=norm_nonneg (fun t=>f (i::t)) r
    simp only [norm]
    rw [ih m (f:=f) (by omega),ih (fun t=>m (i::t)) (f:=fun t=>f (i::t)) (by omega),
      Int.mul_add]

theorem rotate (a b : Int) (m f : Form I) (r : List I) :
    norm (fun t=>b*m t+a*f t) r+b*norm (fun t=>a*m t-f t) r=
    (b+a^2)*(b*norm m r+norm f r) := by
  induction r generalizing m f with
  | nil => simp only [norm];grind only
  | cons i r ih =>
    have u:=ih m f
    have v:=ih (fun t=>m (i::t)) (fun t=>f (i::t))
    simp only [norm]
    grind only

theorem ext_double (x : Vec I) (m : Form I) (r : List I) :
    ext x (ext x m) r=0 := by
  have h:=ext_swap x x m r
  omega

theorem contract (x : Vec I) (m : Form I) (r : List I) :
    norm (ext x m) r≤sq x r*norm m r := by
  induction r generalizing m with
  | nil => simp [norm,ext,sq]
  | cons i r ih =>
    let a:=x i
    let b:=sq x r
    let f:=fun t=>m (i::t)
    let g:=ext x f
    have h:=ih m
    have k : norm g r≤b*norm f r := ih f
    have s : 0≤b := sq_nonneg _ _
    change norm (ext x m) r+norm (fun t=>a*m t-g t) r ≤
      (a^2+b)*(norm m r+norm f r)
    by_cases z:b=0
    · change norm (ext x m) r≤b*norm m r at h
      rw [z,Int.zero_mul] at h k
      have z' : norm g r=0 := Int.le_antisymm k (norm_nonneg _ _)
      rw [norm_drop a m z',z,Int.add_zero,Int.mul_add]
      have := Int.mul_nonneg (nonneg a) (norm_nonneg f r)
      omega
    have p : 0<b := by omega
    let w:=fun t=>b*m t+a*g t
    have e : ext x w=(fun t=>b*ext x m t) := by
      funext t
      have l:=ext_linear x g (fun _=>0) (-a) t
      have u:=ext_linear x m (fun t=>(-a)*g t) b t
      have e0 := ext_null x (fun _=>0) (fun _=>rfl) t
      have en : ext x g t=0:=ext_double ..
      simp only [Int.sub_zero,e0,en,Int.mul_zero] at l
      rw [l] at u
      have j : w=(fun t=>b*m t-(-a)*g t) := by funext t;unfold w;grind only
      rw [j,u]
      omega
    have j:=ih w
    rw [e,norm_rescale] at j
    change b^2*norm (ext x m) r≤b*norm w r at j
    rw [Int.pow_succ,Int.pow_one,Int.mul_assoc] at j
    have bound : b*norm (ext x m) r≤norm w r := Int.le_of_mul_le_mul_left j p
    have rot : norm w r+b*norm (fun t=>a*m t-g t) r=
        (b+a^2)*(b*norm m r+norm g r) := rotate a b m g r
    have c:=Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add (Int.le_refl (b*norm m r)) k)
      (Int.add_nonneg s (nonneg a))
    apply Int.le_of_mul_le_mul_left _ p
    rw [←rot] at c
    rw [Int.mul_add]
    have e' : norm w r+b*norm (fun t=>a*m t-g t) r≤b*((a^2+b)*(norm m r+norm f r)) := by
      refine Int.le_trans c (Int.le_of_eq ?_)
      grind only
    exact Int.le_trans (Int.add_le_add bound (Int.le_refl _)) e'


def product : List (Vec I) → List I → Int
  | [],_ => 1
  | x::A,r => sq x r*product A r

theorem product_nonneg (A : List (Vec I)) (r : List I) : 0≤product A r := by
  induction A with
  | nil => exact (by decide : (0:Int)≤1)
  | cons x A ih => exact Int.mul_nonneg (sq_nonneg _ _) ih

theorem norm_empty (r : List I) : norm (minor []) r=1 := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [norm,ih]
    change 1+norm (fun _=>0) r=1
    rw [norm_null,Int.add_zero]

theorem norm_bound (A : List (Vec I)) (r : List I) : norm (minor A) r≤product A r := by
  induction A with
  | nil => exact Int.le_of_eq (norm_empty r)
  | cons x A ih =>
    exact Int.le_trans (contract _ _ _) (Int.mul_le_mul_of_nonneg_left ih (sq_nonneg _ _))

theorem hadamard (A : List (Vec I)) (r : List I) : (minor A r)^2≤product A r :=
  Int.le_trans (norm_le _ _) (norm_bound _ _)

theorem sq_bound {L : Nat} (h : ∀ i,(x i).natAbs≤L) (r : List I) :
    sq x r≤r.length*(L:Int)^2 := by
  induction r with
  | nil => simp [sq]
  | cons i r ih =>
    have z:=h i
    have e : (x i)^2≤(L:Int)^2 := by
      have a:=Int.mul_nonneg (show 0≤(L:Int)-x i by omega)
        (show 0≤(L:Int)+x i by omega)
      have b : ((L:Int)-x i)*((L:Int)+x i)=(L:Int)^2-(x i)^2 := by grind only
      omega
    rw [sq,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem sq_unit (h : ∀ i,(x i).natAbs≤1) (r : List I) :
    sq x r≤(r.length:Int) := by simpa using sq_bound h r

variable {A : List (Vec I)}

theorem product_unit (h : ∀ x∈A,∀ i,(x i).natAbs≤1) (r : List I) :
    product A r≤(r.length:Int)^A.length := by
  induction A with
  | nil => simp [product]
  | cons x A ih =>
    rw [product,List.length_cons,Int.pow_succ,Int.mul_comm ((r.length:Int)^A.length)]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (sq_unit (h _ List.mem_cons_self) r) (product_nonneg _ _))
      (Int.mul_le_mul_of_nonneg_left (ih (fun t m=>h _ (List.mem_cons_of_mem _ m))) (by omega))

theorem extended {L : Nat} (h : ∀ x∈A,∀ i,(x i).natAbs≤1)
    (b : ∀ i,(x i).natAbs≤L) (e : r.length=A.length+1) :
    (ext x (minor A) r)^2≤(r.length:Int)^r.length*(L:Int)^2 := by
  have a:=hadamard (x::A) r
  rw [minor,product] at a
  refine Int.le_trans a ?_
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_right (sq_bound b r) (product_nonneg A r)) ?_
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left (product_unit h r)
    (Int.mul_nonneg (by omega : 0≤(r.length:Int)) (nonneg _))) ?_
  rw [e,Int.pow_succ ((↑(A.length+1):Int)) A.length]
  exact Int.le_of_eq (by grind only)


/-- Two columns without a zero on all selected rows coincide modulo
    two. A minor with odd determinant therefore has at most one. -/
def full (x : Vec I) (r : List I) := ∀ i∈r,x i≠0

theorem col_mod {y : Vec I} (eq : ∀ i∈r,x i%2=y i%2) (m : Form I) :
    ext x m r%2=ext y m r%2 := by
  induction r generalizing m with
  | nil => rfl
  | cons i r ih =>
    have z:=ih (fun j h=>eq _ (List.mem_cons_of_mem _ h)) (fun t=>m (i::t))
    have h : x i*m r%2=y i*m r%2 := by
      rw [Int.mul_emod,eq _ List.mem_cons_self,←Int.mul_emod]
    rw [ext,ext]
    omega

theorem ext_even (x : Vec I) (m : Form I)
    (all : ∀ t : List I,t⊆r → m t%2=0) : ext x m r%2=0 := by
  induction r generalizing m with
  | nil => rfl
  | cons i r ih =>
    have u:=ih (fun t=>m (i::t)) (fun t h=>all _ (List.cons_subset_cons _ h))
    have v:=all r (List.subset_cons_of_subset _ (List.Subset.refl _))
    have z : x i*m r%2=0 := by rw [Int.mul_emod,v];simp
    rw [ext]
    omega

theorem no_second {y : Vec I} {t : List I} (odd : minor (x::A) t%2≠0)
    (inc : t⊆r) (a : ∀ i,(x i).natAbs≤1) (b : ∀ i,(y i).natAbs≤1)
    (hx : full x r) (hy : full y r) (mem : y∈A) : False := by
  have e : ∀ i∈t,x i%2=y i%2 := by
    intro i m
    have := hx i (inc m)
    have := hy i (inc m)
    have := a i
    have := b i
    omega
  apply odd
  rw [minor,col_mod e (minor A)]
  change minor (y::A) t %2=0
  rw [duplicate mem]
  rfl

theorem sq_loss (h : ∀ i,(x i).natAbs≤1) (v : ¬full x r) :
    sq x r < (r.length:Int) := by
  induction r with
  | nil => exact (v (by simp [full])).elim
  | cons i r ih =>
    have b:=h i
    rw [sq,List.length_cons,Int.natCast_add,Int.natCast_one]
    by_cases u:x i=0
    · have :=sq_unit h r
      rw [u];simp;omega
    have w:¬full x r := by
      intro z
      apply v
      intro j m
      rcases List.mem_cons.mp m with e|e
      · rw [e];exact u
      exact z _ e
    have:=ih w
    have g : (x i)^2=1 := by
      have l : x i=1 ∨ x i= -1 := by omega
      rcases l with e|e <;> rw [e] <;> decide
    omega

theorem loss_all (small : ∀ x∈A,∀ i,(x i).natAbs≤1)
    (h : ∀ x∈A,¬full x r) (len : r.length=5) :
    product A r≤(4:Int)^A.length := by
  induction A with
  | nil => simp [product]
  | cons x A ih =>
    have w:=sq_loss (small _ List.mem_cons_self) (h _ List.mem_cons_self)
    have z:=ih (fun t m=>small _ (List.mem_cons_of_mem _ m))
      (fun t m=>h _ (List.mem_cons_of_mem _ m))
    rw [product,List.length_cons,Int.pow_succ,Int.mul_comm _ 4]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (show sq x r≤4 by omega)
      (product_nonneg _ _)) (Int.mul_le_mul_of_nonneg_left z (by decide))

theorem odd_product {t : List I} (small : ∀ x∈A,∀ i,(x i).natAbs≤1)
    (odd : minor A t%2≠0) (inc : t⊆r) (len : r.length=5) :
    4*product A r≤5*(4:Int)^A.length := by
  induction A generalizing t with
  | nil => simp [product]
  | cons x A ih =>
    have a:=small x List.mem_cons_self
    have b : ∀ y∈A,∀ i,(y i).natAbs≤1:=fun y m=>small _ (List.mem_cons_of_mem _ m)
    rw [product,List.length_cons,Int.pow_succ]
    by_cases hx : full x r
    · have no : ∀ y∈A,¬full y r :=
        fun y m hy => no_second odd inc a (b _ m) hx hy m
      have w:=sq_unit a r
      have j:=Int.mul_le_mul_of_nonneg_right (show sq x r≤5 by omega) (product_nonneg A r)
      have z:=Int.mul_le_mul_of_nonneg_left (loss_all b no len) (by decide : (0:Int)≤5)
      omega
    have sub : ∃ u : List I,u⊆t ∧ minor A u%2≠0 := by
      apply Classical.byContradiction
      intro h
      exact odd (ext_even x (minor A) fun u m=>Classical.byContradiction fun e=>h ⟨u,m,e⟩)
    obtain ⟨u,d,o⟩:=sub
    have w:=sq_loss a hx
    have j:=Int.mul_le_mul_of_nonneg_right (show sq x r≤4 by omega) (product_nonneg A r)
    have z:=ih b o (List.Subset.trans d inc)
    omega

theorem odd_five (small : ∀ x∈A,∀ i,(x i).natAbs≤1)
    (odd : minor A r%2≠0) (l : r.length=5) (k : A.length=5) :
    (minor A r).natAbs ≤ 35 := by
  have u:=hadamard A r
  have h:=odd_product small odd (List.Subset.refl _) l
  rw [k] at h
  by_cases p : (minor A r).natAbs ≤ 35
  · exact p
  have w : (minor A r)^2≥1296 := by
    have e : minor A r≤ -36 ∨ 36≤minor A r := by omega
    rw [Int.pow_succ,Int.pow_one]
    rcases e with e|e
    · rw [←Int.neg_mul_neg (minor A r) (minor A r)]
      have a : 36≤ -minor A r := by omega
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right a (by decide : (0:Int)≤36))
        (Int.mul_le_mul_of_nonneg_left a (by omega))
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right e (by decide : (0:Int)≤36))
      (Int.mul_le_mul_of_nonneg_left e (by omega))
  omega

#print axioms hadamard
#print axioms extended
#print axioms odd_five
end FiniteShift.Volume
