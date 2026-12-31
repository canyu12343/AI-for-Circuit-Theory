import CyclicSharperMinor
import CyclicTightSlope

/-!
Forcing a sparse row into the maximal invertible minor.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {I : Type} {A B : List (Vec I)} {b c : Vec I} {k L N : Nat}

theorem choose_first (A : List (Vec I)) (j : I) (hit : ∃ x∈A, x j ≠ 0) :
    ∃ (B : List (Vec I)) (rs : List I), B⊆A ∧ (j::rs).length=B.length ∧
    minor B (j::rs) ≠ 0 ∧ ∀ i x, x∈A → minor (x::B) (i::j::rs) = 0 := by
  let P := fun n => ∃ (B : List (Vec I)) (rs : List I), B⊆A ∧ rs.length=n ∧
                                      B.length=n+1 ∧ minor B (j::rs) ≠ 0
  obtain ⟨x,hx,non⟩ := hit
  have init : P 0 := ⟨[x],[],by simpa using hx,rfl,rfl,by simpa [minor,ext] using non⟩
  obtain ⟨n,_,⟨B,rs,sub,rows,cols,ne⟩,maxi⟩:=achieve P A.length init
  refine ⟨B,rs,sub,by simp [rows,cols],ne,?_⟩
  intro i x e
  apply Classical.byContradiction
  intro v
  have ss : x::B ⊆ A := List.cons_subset.mpr ⟨e,sub⟩
  have l:=(minor_unique v).length_le_of_subset ss
  have t : minor (x::B) (j::i::rs) ≠ 0 := by
    apply Int.natAbs_ne_zero.mp
    rw [← row_perm (List.Perm.swap j i rs)]
    exact Int.natAbs_ne_zero.mpr v
  simp only [List.length_cons,cols] at l
  have a:=maxi (n+1) ⟨x::B,i::rs,ss,by simp [rows],by simp [cols],t⟩ (by omega)
  omega

theorem weight_append (x : Vec I) (l r : List I) :
    weight x (l++r) = weight x l + weight x r := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    simp only [List.cons_append,weight,ih,Nat.add_assoc]

theorem weight_mono {l r : List I} (x : Vec I) (nd : l.Nodup) (sub : l ⊆ r) :
    weight x l ≤ weight x r := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨r₁,r₂,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    have new : l ⊆ r₁++r₂ := by
      intro j m
      have w := sub (List.mem_cons_of_mem i m)
      rcases List.mem_cons.mp (List.perm_middle.subset w) with z|k
      · exact False.elim (no (z ▸ m))
      · exact k
    have v := ih n new
    rw [weight_append] at v
    rw [weight_append,weight,weight]
    omega

theorem sparse_bound {rs : List I} {j : I} (len : rs.length=B.length)
    (small : ∀ x∈B, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (pos : 0 < L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (budget : (b j).natAbs + weight (fun x : Vec I => x j) B * L ≤ 2*L) :
    (minor (b::B) (j::rs)).natAbs ≤ L * (2 * box B.length) := by
  have b₀ := Tight.minor_bound small len
  have b₁ : ∀ t, t.Sublist B → t.length+1=B.length →
      (minor (b::t) rs).natAbs ≤ L * box B.length := by
    intro t ht l
    rw [← l]
    exact augmented_bound (fun _ h => small _ (ht.subset h)) pos rhs (len.trans l.symm)
  have e := ext_sub (m:=fun t => minor (b::t) rs) (fun x : Vec I => x j) b₁
  rw [expand_row,ext]
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ b₀) e)
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ budget) (Nat.le_of_eq (by ac_rfl))


def Suitable (A : List (Vec I)) (b : Vec I) (N : Nat) :=
  ∃ (B : List (Vec I)) (rs : List I), B⊆A ∧ rs.length=B.length ∧
    minor B rs ≠ 0 ∧ (∀ i x, x∈A → minor (x::B) (i::rs) = 0) ∧
    ∀ i, (minor (b::B) (i::rs)).natAbs < N

theorem solve (len : A.length ≤ k) (small : ∀ x ∈ A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (basis : Suitable A b N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box k ∧ Span A (fun i => q*c i) := by
  obtain ⟨B,rows,sub,l,non,ann,cap⟩ := basis
  have u := Nat.le_trans ((minor_unique non).length_le_of_subset sub) len
  have sm : ∀ x∈B, ∀ i, -1 ≤ x i ∧ x i ≤ 2 := fun x hx => small x (sub hx)
  refine ⟨minor B rows, non, Nat.le_trans (Tight.minor_bound sm l) (box_mono u), ?_⟩
  have z : ∀ i, minor (c::B) (i::rows) = 0 := by
    intro i
    have f := sol.kills (ann i)
    rw [minor,ext_first] at f
    have lt := cap i
    change (ext b (minor B) (i::rows)).natAbs < N at lt
    have e : (N:Int)*ext c (minor B) (i::rows) = ext b (minor B) (i::rows) := by omega
    have van : ext b (minor B) (i::rows) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=N) ⟨_,e.symm⟩ lt
    rw [van] at e
    exact (Int.mul_eq_zero.mp e).resolve_left (by omega)
  have p := ext_span (m:=fun i t => minor B (i::t)) (minor_span sub) c rows
  have e : (fun i => minor B rows*c i) = (fun i => ext c (fun t => minor B (i::t)) rows) := by
    funext i
    have w := z i
    rw [minor,ext] at w
    rw [Int.mul_comm]
    omega
  rw [e]
  exact p


theorem sparse_basis (len : A.length ≤ k) (small : ∀ x∈A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (pos : 0 < L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (j : I) (hit : ∃ x∈A, x j ≠ 0)
    (budget : (b j).natAbs + weight (fun x : Vec I => x j) A * L ≤ 2*L)
    (large : L*(2*box k) < N) : Suitable A b N := by
  obtain ⟨B,rs,sub,l,non,ann⟩ := choose_first A j hit
  refine ⟨B,j::rs,sub,l,non,ann,?_⟩
  intro i
  have nd := minor_unique non
  have p := Nat.le_trans (nd.length_le_of_subset sub) len
  have w := weight_mono (fun x : Vec I => x j) nd sub
  have u := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right L w) _) budget
  rw [row_perm (List.Perm.swap j i rs)]
  have bound := sparse_bound (rs:=i::rs) l (fun _ h => small _ (sub h)) pos rhs u
  exact Nat.lt_of_le_of_lt (Nat.le_trans bound
    (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 2 (box_mono p)))) large

theorem regular_basis (len : A.length ≤ k) (pos : 0 < L)
    (ex : ∀ i, Exceptional Prod.snd (packed b L A) (fun t => t.1 i))
    (large : L*spike (k+1)<N) : Suitable A b N := by
  obtain ⟨B,rs,sub,l,non,ann⟩ := select_minor A
  refine ⟨B,rs,sub,l,non,ann,?_⟩
  intro i
  have p := Nat.le_trans ((minor_unique non).length_le_of_subset sub) len
  have s : packed b L B ⊆ packed b L A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact List.mem_cons_self
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,sub hy,rfl⟩)
  have bound := packed_bound pos (fun i => (ex i).restrict s)
    (show (i::rs).length = B.length+1 by simp [l])
  exact Nat.lt_of_le_of_lt (Nat.le_trans bound
    (Nat.mul_le_mul_left L (spike_mono (Nat.add_le_add_right p 1)))) large

end Breakpoint.Sharper
