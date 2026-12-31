import Eliminate

/- A simultaneous rational approximation in a box, by colliding two
residue vectors. The chosen maximal coordinate is omitted from the code. -/
namespace Safe.Block
variable {ι : Type} {p M : Nat} {l : List ι}

def code (p : Nat) (f : ι → Nat) : List ι → Nat
  | [] => 0
  | i::is => p * code p f is + f i

theorem code_lt {f : ι → Nat} (lt : ∀ i, f i < p) (l : List ι) :
    code p f l < p^l.length := by
  induction l with
  | nil => simp [code]
  | cons i t ih =>
    have size := Nat.mul_le_mul_left p (show code p f t + 1 ≤ p^t.length from ih)
    have := lt i
    rw [Nat.mul_add,Nat.mul_one] at size
    rw [code,List.length_cons,Nat.pow_succ,Nat.mul_comm (p^t.length)]
    omega

theorem code_same {f g : ι → Nat} (lf : ∀ i, f i < p) (lg : ∀ i, g i < p)
    (eq : code p f l = code p g l) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [code,code] at eq
    have hf := lf i
    have hg := lg i
    have eq' : code p f t = code p g t := by
      rcases Nat.lt_trichotomy (code p f t) (code p g t) with lt|ok|gt
      · have step := Nat.mul_le_mul_left p (show code p f t + 1 ≤ code p g t from lt)
        rw [Nat.mul_add,Nat.mul_one] at step
        omega
      · exact ok
      have step := Nat.mul_le_mul_left p (show code p g t + 1 ≤ code p f t from gt)
      rw [Nat.mul_add,Nat.mul_one] at step
      omega
    rw [eq'] at eq
    exact List.forall_mem_cons.mpr ⟨by omega,ih eq'⟩

theorem collide (N : Nat) (f : Nat → Nat) (e : ∀ i, f i < N) :
    ∃ u v, u<v ∧ v≤N ∧ f u=f v := by
  apply Classical.byContradiction
  intro no
  have nd : ((List.range (N+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem
      (fun {_ v} _ hv lt eq => no ⟨_,v,lt,by have := List.mem_range.mp hv;omega,eq⟩)
  have sub : (List.range (N+1)).map f ⊆ List.range N := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (e v)
  have h := nd.length_le_of_subset sub
  simp at h
  omega

def box (p M : Nat) (a : Int) : Nat :=
  (((p:Int)*(a%M))/M).toNat

theorem box_lt (hp : 0<p) (hm : 0<M) (a : Int) : box p M a < p := by
  have ma : a%(M:Int)<M := Int.emod_lt_of_pos _ (by omega)
  have lt := Int.mul_lt_mul_of_pos_left ma (by omega : (0:Int)<p)
  have ed := (Int.ediv_lt_iff_lt_mul (by omega : (0:Int)<M)).mpr lt
  unfold box
  omega

theorem box_close {a b : Int} (hm : 0<M) (same : box p M a=box p M b) :
    ((p:Int)*((a-b)-(M:Int)*(a/M-b/M))).natAbs<M := by
  have rng (u : Int) :
      let v := (box p M u:Int)*M
      v≤p*(u%(M:Int)) ∧ p*(u%(M:Int))<v+M := by
    have hp : (0:Int)≤p := by omega
    have pa := Int.mul_nonneg hp (Int.emod_nonneg u (by omega : (M:Int)≠0))
    unfold box
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg pa (by omega))]
    have h₁ := Int.ediv_mul_le (p*(u%(M:Int))) (by omega : (M:Int)≠0)
    have h₂ := Int.emod_add_ediv_mul (p*(u%(M:Int))) M
    have h₃ := Int.emod_lt_of_pos (p*(u%(M:Int))) (by omega : (0:Int)<M)
    omega
  have ra := rng a
  have rb := rng b
  rw [same] at ra
  have eq : (a-b)-(M:Int)*(a/M-b/M)=a%M-b%M := by
    rw [Int.mul_sub]
    have := Int.emod_add_mul_ediv a M
    have := Int.emod_add_mul_ediv b M
    omega
  rw [eq,Int.mul_sub]
  omega

/-- A common q and vector d. Only coordinates occurring in the list matter. -/
theorem approx (hp : 0<p) (hm : 0<M) (x : ι → Int) (l : List ι) :
    ∃ q : Nat, 1≤q ∧ q≤p^l.length ∧ ∃ d : ι → Int, ∀ i ∈ l,
      ((p:Int)*((q:Int)*x i-(M:Int)*d i)).natAbs < M := by
  let f (u : Nat) (i : ι) := box p M (u*x i)
  have lt (u : Nat) (i : ι) : f u i < p := box_lt hp hm _
  obtain ⟨u,v,uv,vm,e⟩ := collide (p^l.length) (fun n => code p (f n) l)
    (fun n => code_lt (lt n) l)
  have same := code_same (lf:=lt u) (lg:=lt v) e
  refine ⟨v-u,by omega,by omega,fun i => v*x i/M-u*x i/M,?_⟩
  intro i hi
  rw [Int.natCast_sub (by omega),Int.sub_mul]
  exact box_close hm (same i hi).symm

#print axioms approx
end Safe.Block
