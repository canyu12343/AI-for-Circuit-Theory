import Std

/- Exact carry separation. Two colours separated by L+1 empty steps
   cannot exchange a carry when digit magnitudes are bounded by 2^L. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

abbrev Digits := Nat → Int

def pref (f : Digits) : Nat → Int
  | 0 => 0
  | n+1 => pref f n+f n*2^n

variable {f g : Digits} {m n L : Nat}

theorem pref_size (hf : ∀ i,(f i).natAbs≤2^L) (n : Nat) :
    (pref f n).natAbs+2^L ≤ 2^L*2^n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref]
    have h := Int.natAbs_add_le (pref f n) (f n*2^n)
    rw [Int.natAbs_mul, Int.natAbs_pow] at h
    have v:=Nat.mul_le_mul_right (2^n) (hf n)
    have z : Int.natAbs 2=2 := rfl
    rw [z] at h
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem pref_flat (f : Digits) (le : m≤n)
    (h : ∀ i, m≤i → i<n → f i=0) : pref f n=pref f m := by
  induction le with
  | refl => rfl
  | @step n l ih =>
    rw [pref, h n l (by omega), ih (fun i a b=>h i a (by omega))]
    simp

theorem tail (f : Digits) (le : m≤n) : (2:Int)^m ∣ pref f n-pref f m := by
  induction le with
  | refl => simp
  | @step n l ih =>
    have hh : (2:Int)^m ∣ f n*2^n := by
      refine ⟨f n*2^(n-m),?_⟩
      have z:(2:Int)^n=2^m*2^(n-m) := by
        rw [←Int.pow_add, Nat.add_sub_of_le l]
      rw [z];grind
    rw [pref, show pref f n + f n*2^n - pref f m = (pref f n - pref f m) + f n*2^n by omega]
    exact Int.dvd_add ih hh

theorem pref_div (end0 : pref f n+pref g n=0) (le : m≤n) :
    (2:Int)^m ∣ pref f m+pref g m := by
  have w:=Int.dvd_add (tail f le) (tail g le)
  have e : pref f m+pref g m = 0-((pref f n-pref f m)+(pref g n-pref g m)) := by omega
  rw [e]
  exact Int.dvd_sub (Int.dvd_zero _) w

theorem gap (hf : ∀ i,(f i).natAbs≤2^L)
    (empty : ∀ i, i<m → m≤i+L → f i=0) (div : (2:Int)^m ∣ pref f m) :
    pref f m=0 := by
  have eq : pref f m=pref f (m-L) :=
    pref_flat f (by omega) (fun i a b=>empty i b (by omega))
  by_cases k:L≤m
  · refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div ?_
    have h:=pref_size hf (m-L)
    rw [←Nat.pow_add,show L+(m-L)=m by omega] at h
    rw [eq,Int.natAbs_pow]
    have := Nat.two_pow_pos L
    change _ < 2^m
    omega
  rw [eq,show m-L=0 by omega]
  rfl

/-- At every cut at least one of the two partial sums is zero. -/
theorem dichotomy (hf : ∀ i,(f i).natAbs≤2^L) (hg : ∀ i,(g i).natAbs≤2^L)
    (sep : ∀ i j, f i≠0 → g j≠0 → i≤j+L → j≤i+L → False)
    (sum0 : pref f n+pref g n=0) (le : m≤n) : pref f m=0 ∨ pref g m=0 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    have d:=pref_div sum0 (show m≤n by omega)
    have h:=ih (by omega)
    simp only [pref]
    by_cases u:f m≠0
    · have t:g m=0 := Classical.byContradiction (fun w=>sep m m u w (by omega) (by omega))
      right
      rw [t,Int.zero_mul,Int.add_zero]
      rcases h with z|z
      · refine gap hg (fun i a b=>Classical.byContradiction
          (fun w=>sep m i u w b (by omega))) ?_
        simpa [z] using d
      exact z
    have v:f m=0 := Classical.byContradiction u
    rw [v,Int.zero_mul,Int.add_zero]
    by_cases t:g m≠0
    · left
      rcases h with z|z
      · exact z
      refine gap hf (fun i a b=>Classical.byContradiction
          (fun w=>sep i m w t (by omega) b)) ?_
      simpa [z] using d
    have e:g m=0:=Classical.byContradiction t
    simpa [e] using h

theorem separated (hf : ∀ i,(f i).natAbs≤2^L) (hg : ∀ i,(g i).natAbs≤2^L)
    (sep : ∀ i j, f i≠0 → g j≠0 → i≤j+L → j≤i+L → False)
    (sum0 : pref f n+pref g n=0) : pref f n=0 := by
  have := dichotomy hf hg sep sum0 (Nat.le_refl _)
  omega

variable {S : Type} {s : List S}

def total (s : List S) (w : S → Int) : Int := (s.map w).sum

theorem total_cons (x : S) (s : List S) (w : S → Int) :
    total (x::s) w=w x+total s w := by simp [total]

theorem total_add (s : List S) (v w : S → Int) :
    total s (fun i => v i+w i) = total s v+total s w := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [total_cons,ih];omega

theorem total_congr {v w : S → Int} (h : ∀ i∈s,v i=w i) : total s v=total s w := by
  exact congrArg List.sum (List.map_congr_left h)

theorem total_zero {v : S → Int} (h : ∀ i∈s,v i=0) : total s v=0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [total_cons, h _ List.mem_cons_self,ih (fun i e=>h i (List.mem_cons_of_mem _ e))]
    rfl

def mass (s : List S) (a : S→Int) (e : S→Nat) (i : Nat) :=
  (s.map fun t=>if e t=i then (a t).natAbs else 0).sum

def digit (s : List S) (a : S→Int) (e : S→Nat) : Digits :=
  fun i=>total s (fun t=>if e t=i then a t else 0)

theorem digit_le {a b : S→Int} (h : ∀ t∈s,(b t).natAbs≤(a t).natAbs) (e : S→Nat) (i : Nat) :
    (digit s b e i).natAbs ≤ mass s a e i := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    have g:=ih (fun t m=>h t (List.mem_cons_of_mem _ m))
    simp only [digit, total_cons,mass, List.map_cons,List.sum_cons] at g ⊢
    split
    · exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h _ List.mem_cons_self) g)
    simpa using g

theorem pref_add (f g : Digits) (m : Nat) :
    pref (fun k=> f k+g k) m = pref f m + pref g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pref,ih];grind

theorem monomial (x : Int) (k : Nat) (lt : k<n) :
    pref (fun i=> if k=i then x else 0) n = x*2^k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pref]
    by_cases e:k=n
    · rw [ite_eq_left e]
      have h := pref_flat (fun i=> if k=i then x else 0) (Nat.zero_le n)
        (fun i _ a => by simp [show k≠i by omega])
      rw [h];simp [pref,e]
    rw [ite_eq_right e,ih (by omega)]
    simp

theorem recombine (a : S→Int) (e : S→Nat) (high : ∀ t∈s,e t < n) :
    pref (digit s a e) n=total s (fun i=>a i*2^(e i)) := by
  induction s with
  | nil =>
    exact pref_flat _ (Nat.zero_le _) (fun _ _ _=>rfl)
  | cons x s ih =>
    have eq : digit (x::s) a e=(fun i=> (if e x=i then a x else 0)+digit s a e i) := by
      funext i;rw [digit,total_cons];rfl
    rw [eq,pref_add,monomial _ _ (high x List.mem_cons_self),
      ih (fun t h=>high _ (List.mem_cons_of_mem _ h)),total_cons]

theorem some_term {a : S→Int} {e : S→Nat} {i : Nat} (h : digit s a e i ≠ 0) :
    ∃ t∈s, e t=i ∧ a t≠0 := by
  apply Classical.byContradiction
  intro no
  apply h
  apply total_zero
  intro t ht
  split
  next f => exact Classical.byContradiction (fun w=>no ⟨t,ht,f,w⟩)
  rfl

theorem total_high (s : List S) (e : S→Nat) : ∃ n,∀ t∈s,e t<n := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨n,g⟩:=ih
    refine ⟨n+e x+1,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · omega
    have:=g t m;omega

/-- Powers at distance at most L receive the same slope.  No sorting, no
    fixed number of terms, and no divisibility tests on external data. -/
theorem split_sum (s : List S) (a : S → Int) (e : S → Nat) (slope : S → Int)
    (light : ∀ i,mass s a e i≤2^L)
    (adj : ∀ t∈s,∀ u∈s,e t≤e u+L → e u≤e t+L → slope t=slope u)
    (zero : total s (fun i => a i*2^(e i))=0) (z : Int) :
    total s (fun i => if slope i=z then a i*2^(e i) else 0)=0 := by
  let h := fun i=> if slope i=z then a i else 0
  let j := fun i=> if slope i=z then 0 else a i
  obtain ⟨n,hn⟩:=total_high s e
  have hv : ∀ i,(digit s h e i).natAbs≤2^L := by
    intro i
    refine Nat.le_trans (digit_le ?_ e _) (light i)
    intro t _; simp only [h];split <;> simp
  have jv : ∀ i,(digit s j e i).natAbs≤2^L := by
    intro i
    refine Nat.le_trans (digit_le ?_ e _) (light i)
    intro t _; simp only [j];split <;> simp
  have gap0 : ∀ x y, digit s h e x≠0 → digit s j e y≠0 → x≤y+L → y≤x+L → False := by
    intro x y a' b' le ge
    obtain ⟨t,ht,rfl,nn⟩:=some_term a'
    obtain ⟨u,hu,rfl,mm⟩:=some_term b'
    have v:=adj t ht u hu le ge
    simp only [h,j,v] at nn mm
    split at nn <;> simp_all only [ite_true,ite_false,not_true_eq_false,ne_eq]
  have ok : pref (digit s h e) n+pref (digit s j e) n=0 := by
    rw [recombine _ _ hn,recombine _ _ hn,← total_add]
    refine Eq.trans (total_congr (w:=fun i=>a i * 2^(e i)) ?_) zero
    intro t _
    simp only [h,j]
    split <;> simp
  have p:=separated hv jv gap0 ok
  rw [recombine _ _ hn] at p
  refine Eq.trans (total_congr ?_) p
  intro t _
  simp only [h];split <;> simp

#print axioms split_sum
end Breakpoint
