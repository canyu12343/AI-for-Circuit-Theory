import QfMinor

/- Eliminate an arbitrary number of disjoint private coordinates. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

variable {I J : Type} {A : List (Vec I)} {x y : Vec I}

abbrev PairAt (group : I → J) := {t : I × I // group t.1 = group t.2}

def diff (g : I → J) (e : Vec I) (x : Vec I) : Vec (PairAt g) :=
  fun p => let i:=p.val.1; let j:=p.val.2
           if e i=0 then x i else e j*x i - e i*x j

variable {e : Vec I} {g : I → J}

theorem diff_sub (g : I → J) (e x y : Vec I) :
    diff g e (fun i => x i-y i) = (fun p => diff g e x p-diff g e y p) := by
  funext p
  simp only [diff]
  split <;> grind

theorem diff_mul (g : I → J) (e x : Vec I) (a : Int) :
    diff g e (fun i => a*x i) = (fun p => a*diff g e x p) := by
  funext p
  simp only [diff]
  split <;> grind

theorem diff_kills (g : I → J) (e : Vec I) (s : Vec J) :
    diff g e (fun i => e i*s (g i)) = (fun _ => 0) := by
  funext p
  simp only [diff]
  have h:=p.property
  split <;> grind

theorem diff_kernel (he : ∀ i, (e i).natAbs≤1) (z : ∀ p,diff g e x p=0) :
    ∃ s : Vec J, ∀ i, x i = e i*s (g i) := by
  have h : ∀ y, ∃ t : Int, ∀ i, g i=y → x i=e i*t := by
    intro y
    by_cases k:∃ j,g j=y ∧ e j≠0
    · obtain ⟨j,hj,n⟩:=k
      refine ⟨e j*x j, ?_⟩
      intro i hi
      have w:=z ⟨(j,i),hj.trans hi.symm⟩
      simp only [diff,n,↓reduceIte] at w
      have := he j
      have v:e j=1 ∨ e j= -1 := by omega
      grind
    refine ⟨0,?_⟩
    intro i hi
    have w:=z ⟨(i,i),rfl⟩
    have u:e i=0 := Classical.byContradiction (fun v=>k ⟨i,hi,v⟩)
    simpa [diff,u] using w
  exact ⟨fun y => Classical.choose (h y), fun i => Classical.choose_spec (h (g i)) i rfl⟩

theorem diff_bounded {b : Nat} (g : I → J)
    (he : ∀ i, (e i).natAbs≤1) (hx : ∀ i, (x i).natAbs≤b) (p : PairAt g) :
    (diff g e x p).natAbs ≤ 2*b := by
  unfold diff
  dsimp only
  split
  · have := hx p.val.1
    omega
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul,Nat.two_mul]
  have h : ∀ i j, (e i).natAbs * (x j).natAbs ≤ b :=
    fun i j => by simpa using Nat.mul_le_mul (he i) (hx j)
  exact Nat.add_le_add (h _ _) (h _ _)

theorem Span.project (g : I → J) (e : Vec I) (h : Span A x) :
    Span (A.map (diff g e)) (diff g e x) := by
  induction h with
  | zero =>
    rw [show diff g e (fun _ => 0) = (fun _ => 0) by funext p; simp [diff]]
    exact .zero
  | one h => exact .one (List.mem_map.mpr ⟨_,h,rfl⟩)
  | sub _ _ u v => rw [diff_sub];exact .sub u v
  | mul a _ h => rw [diff_mul];exact .mul a h

theorem Span.pullback {w : Vec (PairAt g)} (h : Span (A.map (diff g e)) w) :
    ∃ v, Span A v ∧ diff g e v=w := by
  induction h with
  | zero => exact ⟨_,.zero,by funext p; simp [diff]⟩
  | one h =>
    obtain ⟨x,m,rfl⟩:=List.mem_map.mp h
    exact ⟨_,.one m,rfl⟩
  | sub _ _ u v =>
    obtain ⟨a,ha,rfl⟩:=u
    obtain ⟨b,hb,rfl⟩:=v
    exact ⟨_,.sub ha hb,diff_sub ..⟩
  | mul a _ u =>
    obtain ⟨b,hb,rfl⟩:=u
    exact ⟨_,.mul a hb,diff_mul ..⟩

/-- Unboundedly many groups, each with one private variable. -/
theorem private_slope (A : List (Vec I)) (b c e : Vec I) (g : I → J) (s : Vec J)
    (k N L : Nat) (length : A.length ≤ k) (small : ∀ x∈A, ∀ i,(x i).natAbs ≤ 1)
    (he : ∀ i,(e i).natAbs ≤ 1) (rhs : ∀ i,(b i).natAbs ≤ L)
    (large : (k+1)*(2*L)*size k < N)
    (sol : Span A (fun i => (N:Int)*c i-b i-e i*s (g i))) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤size k ∧ ∃ r : Vec J, Span A (fun i => q*c i-e i*r (g i)) := by
  have p := sol.project g e
  rw [diff_sub,diff_kills,diff_sub,diff_mul] at p
  simp only [Int.sub_zero] at p
  have wt : ∀ x∈A.map (diff g e), ∀ i,(x i).natAbs≤2 := by
    intro x m
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp m
    exact diff_bounded g he (small _ hy)
  obtain ⟨q,hq,bq,a⟩ := slope _ _ _ k N (2*L) (by simpa using length :
    (A.map (diff g e)).length ≤ k) wt (diff_bounded g he rhs) large p
  obtain ⟨v,hv,eq⟩:=a.pullback
  have e0:∀ i,diff g e (fun j => q*c j-v j) i=0 := by
    rw [diff_sub,diff_mul,eq]
    simp
  obtain ⟨t,ht⟩:=diff_kernel he e0
  refine ⟨q,hq,bq,t,?_⟩
  have e' : (fun i => q*c i-e i*t (g i))=v := by
    funext i
    have:=ht i
    omega
  rw [e']
  exact hv

def dot {K : Type} (r : List K) (a u : K → Int) : Int :=
  match r with
  | [] => 0
  | j::js => a j*u j + dot js a u

variable {K : Type} {r : List K} {a : K → Int} {d : K → Vec I}

theorem dot_zero (r : List K) (a : K → Int) : dot r a (fun _ => 0)=0 := by
  induction r <;> simp_all [dot]

theorem dot_sub (r : List K) (a u v : K→Int) :
    dot r a (fun j => u j-v j) = dot r a u-dot r a v := by
  induction r with
  | nil => rfl
  | cons j r h => simp only [dot,h];grind

theorem dot_mul (r : List K) (a u : K→Int) (z : Int) :
    dot r a (fun j => z*u j) = z*dot r a u := by
  induction r with
  | nil => simp [dot]
  | cons j r h => simp only [dot,h];grind

theorem span_dot (r : List K) (d : K → Vec I) (u : K→Int) :
    Span (r.map d) (fun i => dot r (fun j => d j i) u) := by
  induction r with
  | nil => exact .zero
  | cons k r ih =>
    have mov : ∀ {x : Vec I}, Span (r.map d) x → Span ((k::r).map d) x := by
      intro x h
      induction h with
      | zero => exact .zero
      | one h => exact .one (List.mem_cons_of_mem _ h)
      | sub _ _ h g => exact .sub h g
      | mul a _ h => exact .mul a h
    have t : Span ((k::r).map d) (fun i => d k i * u k) := by
      simpa [Int.mul_comm] using Span.mul (u k) (.one List.mem_cons_self : Span (d k::r.map d) (d k))
    exact t.add (mov ih)

theorem dot_unit [DecidableEq K] (r : List K) (a : K → Int) (j : K)
    (nd : r.Nodup) : dot r a (fun t => if t=j then 1 else 0) = if j ∈ r then a j else 0 := by
  induction r with
  | nil => simp [dot]
  | cons k r ih =>
    obtain ⟨no,ok⟩:=List.nodup_cons.mp nd
    rw [dot,ih ok]
    by_cases h:k=j
    · subst k;simp [no]
    simp [h,Ne.symm h]

theorem Span.extract (nd : r.Nodup) (h : Span (r.map d) x) :
    ∃ u : K → Int, ∀ i, dot r (fun j => d j i) u=x i := by
  classical
  induction h with
  | zero => exact ⟨_,fun i=>dot_zero r _⟩
  | one h =>
    obtain ⟨k,m,rfl⟩:=List.mem_map.mp h
    exact ⟨fun t => if t=k then 1 else 0,fun i=>by rw [dot_unit r _ k nd, ite_eq_left m]⟩
  | sub _ _ hu hv =>
    obtain ⟨u,hu⟩:=hu
    obtain ⟨v,hv⟩:=hv
    exact ⟨fun j => u j-v j,fun i=>by rw [dot_sub,hu i,hv i]⟩
  | mul a _ hu =>
    obtain ⟨u,hu⟩:=hu
    exact ⟨fun j => a*u j,fun i=>by rw [dot_mul,hu i]⟩


def affine (r : List K) (a : K→Int) (c e n s : Int) (v : K→Int) :=
  n*c + dot r a v + e*s

/-- Integer slopes, retaining private coordinates and a single common denominator. -/
theorem allSlopes (d : K → Vec I) (c e : Vec I) (g : I → J) (s : Vec J) (u : K → Int)
    (k N L : Nat) (nd : r.Nodup) (length : r.length ≤ k)
    (small : ∀ j∈r, ∀ i,(d j i).natAbs ≤ 1) (he : ∀ i,(e i).natAbs ≤ 1)
    (rhs : ∀ i,(affine r (fun j => d j i) (c i) (e i) N (s (g i)) u).natAbs≤L)
    (large : (k+1)*(2*L)*size k < N) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤size k ∧ ∃ (t : Vec J) (v : Vec K),
      ∀ i,affine r (fun j => d j i) (c i) (e i) q (t (g i)) v=0 := by
  let b:=fun i => affine r (fun j => d j i) (c i) (e i) N (s (g i)) u
  have sm : ∀ x∈r.map d, ∀ i,(x i).natAbs≤1 := by
    intro x h
    obtain ⟨j,m,rfl⟩:=List.mem_map.mp h
    exact small _ m
  have sol : Span (r.map d) (fun i => (N:Int)*c i-b i-e i*((-1)*s (g i))) := by
    have w : (fun i => (N:Int)*c i-b i-e i*((-1)*s (g i))) =
        (fun i => (-1)*dot r (fun j => d j i) u) := by
      funext i;unfold b affine;grind
    rw [w]
    exact .mul _ (span_dot ..)
  obtain ⟨q,nq,bq,t,a⟩:= private_slope (r.map d) b c e g (fun j => (-1)*s j) k N L
    (by simpa using length) sm he rhs large sol
  obtain ⟨v,w⟩:=a.extract nd
  refine ⟨q,nq,bq,fun j => (-1)*t j,fun j => (-1)*v j,?_⟩
  intro i
  unfold affine
  rw [dot_mul,w i]
  grind

#print axioms private_slope
#print axioms allSlopes
end Breakpoint
