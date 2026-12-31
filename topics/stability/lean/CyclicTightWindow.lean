import QfSlots

/-!
Coefficients on one path occur at distances at least N. For N>L
we can charge each path only once per window of L+1 positions. This
uses the floor of the binary logarithm in the gap test.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
variable {I : Type} {s : List I} {a b p : I → Int} {e : I → Nat} {L m n : Nat}

def window (L : Nat) (s : List I) (a p : I → Int) (z : Int) :=
  (s.map (fun i => if z ≤ p i ∧ p i ≤ z + (L:Int) then (a i).natAbs else 0)).sum

theorem window_cons (L : Nat) (x : I) (s : List I) (a p : I → Int) (z : Int) :
    window L (x::s) a p z =
      (if z ≤ p x ∧ p x ≤ z + (L:Int) then (a x).natAbs else 0) + window L s a p z := by
  simp [window]

theorem window_append (L : Nat) (s t : List I) (a p : I → Int) (z : Int) :
    window L (s++t) a p z = window L s a p z + window L t a p z := by
  simp [window]

theorem shifted_window {o : Int} (ho : ∀ i∈s, 0 ≤ o+p i)
    (small : ∀ z, window L s a p z < 2^(L+1)) (z : Int) :
    window L s a (fun i => ((o+p i).toNat:Int)) z < 2^(L+1) := by
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (small (z-o))
  unfold window
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i hi
  simp only [Int.toNat_of_nonneg (ho i hi)]
  have eq : (z ≤ o+p i ∧ o+p i ≤ z+(L:Int)) ↔
      (z-o ≤ p i ∧ p i ≤ z-o+(L:Int)) := by omega
  simp only [eq]

private theorem trunc_monomial (u : Int) (k n : Nat) :
    pref (fun i => if k=i then u else 0) n = if k<n then u*2^k else 0 := by
  split
  · exact monomial _ _ (by omega)
  exact pref_flat _ (Nat.zero_le _) (fun i _ h => by simp [show k≠i by omega])

private theorem trunc_cons (x : I) (w : List I) (a : I → Int) (e : I → Nat) (n : Nat) :
    pref (digit (x::w) a e) n =
      (if e x<n then a x*2^(e x) else 0) + pref (digit w a e) n := by
  have f : digit (x::w) a e = fun i => (if e x=i then a x else 0) + digit w a e i := by
    funext i
    rw [digit,total_cons]
    rfl
  rw [f,pref_add,trunc_monomial]

private theorem trunc_delta (small : ∀ i∈s, (b i).natAbs ≤ (a i).natAbs) (e : I → Nat)
    (L n : Nat) :
    (pref (digit s b e) (n+1) - pref (digit s b e) (n-L)).natAbs ≤
    window L s a (fun i => (e i:Int)) (n-L:Nat) * 2^n := by
  induction s with
  | nil =>
    have u : ∀ t, pref (digit [] b e) t = 0 := fun t =>
      pref_flat _ (Nat.zero_le _) (fun _ _ _ => rfl)
    simp [u,window]
  | cons x s ih =>
    rw [trunc_cons,trunc_cons,window_cons,Nat.add_mul]
    have u := ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
    rw [show ∀ p q r t : Int, p+q-(r+t)=(p-r)+(q-t) by intros; omega]
    refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ u)
    by_cases lt : e x < n+1
    · rw [ite_eq_left lt]
      by_cases early : e x < n-L
      · rw [ite_eq_left early,Int.sub_self]
        exact Nat.zero_le _
      rw [ite_eq_right early,Int.sub_zero,ite_eq_left (by omega),Int.natAbs_mul,Int.natAbs_pow,
          show (2:Int).natAbs=2 from rfl]
      exact Nat.mul_le_mul (small x List.mem_cons_self) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [ite_eq_right lt,ite_eq_right (show ¬e x<n-L by omega),Int.sub_self]
    exact Nat.zero_le _

def Prefix (L : Nat) (f : Digits) := ∀ n, (pref f n).natAbs < 2^(n+L)

theorem window_prefix (light : ∀ z,window L s a (fun i => (e i:Int)) z < 2^(L+1))
    (small : ∀ i∈s, (b i).natAbs ≤ (a i).natAbs) : Prefix L (digit s b e) := by
  let f := digit s b e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Nat.two_pow_pos _
    | succ n =>
      have earlier : (pref f (n-L)).natAbs < 2^n := by
        by_cases le : L≤n
        · have u := ih (n-L) (by omega)
          rw [Nat.sub_add_cancel le] at u
          exact u
        rw [show n-L=0 by omega]
        exact Nat.two_pow_pos _
      have diff := trunc_delta small e L n
      have t := light (n-L:Nat)
      have cap : (window L s a (fun i => (e i:Int)) (n-L:Nat) + 1) * 2^n ≤
          2^(n+1+L) := by
        rw [show n+1+L=L+1+n by omega,Nat.pow_add]
        exact Nat.mul_le_mul_right _ t
      rw [Nat.add_mul,Nat.one_mul] at cap
      have w := Int.natAbs_add_le (pref f (n+1) - pref f (n-L)) (pref f (n-L))
      rw [Int.sub_add_cancel] at w
      unfold f at earlier w
      omega

variable {f g : Digits}

theorem gap (hf : Prefix L f)
    (empty : ∀ i, i<m → m≤i+L → f i=0) (div : (2:Int)^m ∣ pref f m) :
    pref f m=0 := by
  have eq : pref f m=pref f (m-L) :=
    pref_flat f (by omega) (fun i a b => empty i b (by omega))
  by_cases le : L≤m
  · apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div
    rw [eq,Int.natAbs_pow,show (2:Int).natAbs=2 from rfl]
    have h := hf (m-L)
    rw [Nat.sub_add_cancel le] at h
    exact h
  rw [eq,show m-L=0 by omega]
  rfl

private theorem two_colours (hf : Prefix L f) (hg : Prefix L g)
    (sep : ∀ i j, f i≠0 → g j≠0 → i≤j+L → j≤i+L → False)
    (sum0 : pref f n+pref g n=0) (le : m≤n) : pref f m=0 ∨ pref g m=0 := by
  induction m with
  | zero => exact Or.inl rfl
  | succ m ih =>
    have d := pref_div sum0 (show m≤n by omega)
    have h := ih (by omega)
    simp only [pref]
    by_cases u : f m≠0
    · have t : g m=0 := Classical.byContradiction (fun w => sep m m u w (by omega) (by omega))
      right
      rw [t,Int.zero_mul,Int.add_zero]
      rcases h with z|z
      · refine gap hg (fun i a b => Classical.byContradiction
          (fun w => sep m i u w b (by omega))) ?_
        simpa [z] using d
      exact z
    have v : f m=0 := Classical.byContradiction u
    rw [v,Int.zero_mul,Int.add_zero]
    by_cases t : g m≠0
    · left
      rcases h with z|z
      · exact z
      refine gap hf (fun i a b => Classical.byContradiction
          (fun w => sep i m w t (by omega) b)) ?_
      simpa [z] using d
    have w : g m=0 := Classical.byContradiction t
    rw [w,Int.zero_mul,Int.add_zero]
    exact h

theorem split_sum (s : List I) (a : I → Int) (e : I → Nat) (rate : I → Int)
    (light : ∀ z,window L s a (fun i => (e i:Int)) z < 2^(L+1))
    (adj : ∀ t∈s,∀ u∈s,e t≤e u+L → e u≤e t+L → rate t=rate u)
    (zero : total s (fun i=>a i*2^(e i))=0) (z : Int) :
    total s (fun i => if rate i=z then a i*2^(e i) else 0)=0 := by
  let h := fun i => if rate i=z then a i else 0
  let j := fun i => if rate i=z then 0 else a i
  obtain ⟨n,hn⟩ := total_high s e
  have hv : Prefix L (digit s h e) := window_prefix light (by
    intro i _
    unfold h
    split <;> simp)
  have jv : Prefix L (digit s j e) := window_prefix light (by
    intro i _
    unfold j
    split <;> simp)
  have sep : ∀ x y, digit s h e x≠0 → digit s j e y≠0 → x≤y+L → y≤x+L → False := by
    intro x y a' b' le ge
    obtain ⟨t,ht,rfl,nn⟩ := some_term a'
    obtain ⟨u,hu,rfl,mm⟩ := some_term b'
    have v := adj t ht u hu le ge
    simp only [h,j,v] at nn mm
    split at nn <;> simp_all only [ite_true,ite_false,not_true_eq_false,ne_eq]
  have ok : pref (digit s h e) n+pref (digit s j e) n=0 := by
    rw [recombine _ _ hn,recombine _ _ hn,← total_add]
    refine Eq.trans (total_congr (w:=fun i => a i * 2^(e i)) ?_) zero
    intro t _
    simp only [h,j]
    split <;> simp
  have p : pref (digit s h e) n=0 := by
    have := two_colours hv jv sep ok (Nat.le_refl _)
    omega
  rw [recombine _ _ hn] at p
  refine Eq.trans (total_congr ?_) p
  intro t _
  simp only [h]
  split <;> simp

theorem dyadic_split {rate : I → Int} (light : ∀ j,window L s a p j < 2^(L+1))
    (same : ∀ i∈s,∀ j∈s,(p i-p j).natAbs≤L → rate i=rate j)
    (z : evalPow s a p=0) (t : Int) :
    evalPow s (fun i=>if rate i=t then a i else 0) p=0 := by
  obtain ⟨o,ho⟩ := has_offset s p
  let e := fun i => (o+p i).toNat
  have adj : ∀ i∈s,∀ j∈s,e i≤e j+L → e j≤e i+L → rate i=rate j := by
    intro i a j b
    unfold e
    have := ho i a
    have := ho j b
    intro h g
    exact same i a j b (by omega)
  have u := split_sum s a e rate (shifted_window ho light) adj ((zero_clear a p ho).mpr z) t
  apply (zero_clear _ _ ho).mp
  refine Eq.trans (total_congr ?_) u
  intro i _
  split <;> simp [e]

end Breakpoint.Tight
