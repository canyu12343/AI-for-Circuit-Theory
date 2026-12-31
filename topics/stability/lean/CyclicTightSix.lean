import CyclicTightTriple

/-!
A six-by-six sign determinant has magnitude at most 160. Pick three
columns with the same parity of the number of negative entries. Their
four normalized row patterns have counts of the same parity. Among
six rows there are at most ten triples of distinct patterns.
-/
namespace Breakpoint.Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1100000
variable {I : Type} {rs : List I} {A : List (Vec I)} {x y z : Vec I}

def negatives (x : Vec I) : List I → Nat
  | [] => 0
  | i::t => (if x i = -1 then 1 else 0) + negatives x t

private def part (x y z : Vec I) (u v : Int) : Vec I :=
  fun i => if y i = u*x i ∧ z i = v*x i then x i else 0

private theorem pieces (hx : Sign x) (hy : Sign y) (hz : Sign z) :
    let a := part x y z 1 1
    let b := part x y z 1 (-1)
    let c := part x y z (-1) 1
    let d := part x y z (-1) (-1)
    x = (fun i => (a i+b i)+(c i+d i)) ∧
    y = (fun i => (a i+b i)-(c i+d i)) ∧
    z = (fun i => 2*(a i+c i) + (-1)*((a i+b i)+(c i+d i))) := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;>
    rcases hx i with h|h <;> rcases hy i with g|g <;> rcases hz i with f|f <;>
    simp [part,h,g,f]

private theorem counts (hx : Sign x) (hy : Sign y) (hz : Sign z) (rs : List I) :
    let a := weight (part x y z 1 1) rs
    let b := weight (part x y z 1 (-1)) rs
    let c := weight (part x y z (-1) 1) rs
    let d := weight (part x y z (-1) (-1)) rs
    a+b+c+d = rs.length ∧ (c+d)%2 = (negatives x rs + negatives y rs)%2 ∧
      (b+d)%2 = (negatives x rs + negatives z rs)%2 := by
  induction rs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i t ih =>
    dsimp only at ih ⊢
    rcases hx i with h|h <;> rcases hy i with g|g <;> rcases hz i with f|f <;>
      simp [weight,negatives,part,h,g,f] at ih ⊢ <;> omega

private theorem two_four {a b c d : Nat} (lo : a+b=2) (hi : c+d=4)
    (par : b%2=c%2) : triCount a b c d ≤ 10 := by
  have u : (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨
      (a=1 ∧ b=1 ∧ ((c=1 ∧ d=3) ∨ (c=3 ∧ d=1))) := by omega
  have p : c*d ≤ 4 := by
    have cases : (c=0 ∧ d=4) ∨ (c=1 ∧ d=3) ∨ (c=2 ∧ d=2) ∨
        (c=3 ∧ d=1) ∨ (c=4 ∧ d=0) := by omega
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    simp [triCount,Nat.mul_assoc] <;> omega

theorem ten_triples {a b c d : Nat} (total : a+b+c+d=6) (h : (c+d)%2=0)
    (g : (b+d)%2=0) : triCount a b c d ≤ 10 := by
  have cases : (a=0 ∧ b=0) ∨ (c=0 ∧ d=0) ∨ (a+b=2 ∧ c+d=4) ∨
      (a+b=4 ∧ c+d=2) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨u,v⟩|⟨u,v⟩
  · simp [triCount]
  · simp [triCount]
  · exact two_four u v (by omega)
  rw [show triCount a b c d = triCount c d a b by unfold triCount; grind only]
  exact two_four v u (by omega)

private theorem three_columns (h : Signs A) (hx : Sign x) (hy : Sign y) (hz : Sign z)
    (len : A.length=3) (l : rs.length=6)
    (eq : negatives x rs % 2 = negatives y rs % 2)
    (eq' : negatives x rs % 2 = negatives z rs % 2) :
    (minor (x::y::z::A) rs).natAbs ≤ 160 := by
  obtain ⟨p,q,r⟩ := pieces hx hy hz
  have e := triple_estimate h (rs:=rs) (by omega) _ _ _ _ p q r
  obtain ⟨size,b,c⟩ := counts hx hy hz rs
  rw [l] at size
  have count := ten_triples size (by omega) (by omega)
  rw [len,show cube 3 = 4 by decide] at e
  omega

private theorem group_parity (A : List (Vec I)) (rs : List I) :
    ∃ B C, A.Perm (B++C) ∧ (∀ x∈B, negatives x rs % 2=0) ∧
      (∀ x∈C, negatives x rs % 2=1) := by
  induction A with
  | nil => exact ⟨[],[],.nil,by simp,by simp⟩
  | cons x A ih =>
    obtain ⟨B,C,perm,b,c⟩ := ih
    by_cases eq : negatives x rs % 2=0
    · exact ⟨x::B,C,.cons x perm,List.forall_mem_cons.mpr ⟨eq,b⟩,c⟩
    exact ⟨B,x::C,(List.Perm.cons x perm).trans List.perm_middle.symm,
      b,List.forall_mem_cons.mpr ⟨by omega,c⟩⟩

theorem sign_six (h : Signs A) (len : A.length=6) (l : rs.length=6) :
    (minor A rs).natAbs ≤ 160 := by
  have use_group (B C : List (Vec I)) (u : Nat) (p : A.Perm (B++C))
      (large : 3 ≤ B.length) (same : ∀ x∈B, negatives x rs % 2=u) :
      (minor A rs).natAbs ≤ 160 := by
    obtain _ | ⟨x,B⟩ := B
    · contradiction
    obtain _ | ⟨y,B⟩ := B
    · contradiction
    obtain _ | ⟨z,B⟩ := B
    · contradiction
    have full : Signs (x::y::z::(B++C)) :=
      fun v m => h v (p.mem_iff.mpr m)
    have tail : Signs (B++C) :=
      fun v m => full _ (by simp [m])
    have n : (B++C).length+3=6 := p.length_eq.symm.trans len
    have n3 : (B++C).length=3 := by omega
    rw [abs_perm p]
    exact three_columns tail (full _ (by simp)) (full _ (by simp)) (full _ (by simp))
      n3 l ((same _ (by simp)).trans (same _ (by simp)).symm)
      ((same _ (by simp)).trans (same _ (by simp)).symm)
  obtain ⟨B,C,perm,b,c⟩ := group_parity A rs
  have n := perm.length_eq
  rw [List.length_append] at n
  by_cases big : 3 ≤ B.length
  · exact use_group B C 0 perm big b
  exact use_group C B 1 (perm.trans List.perm_append_comm) (by omega) c

def shortCube (n : Nat) := if n=6 then 160 else cube n

theorem short_le (n : Nat) : shortCube n ≤ cube n := by
  unfold shortCube
  split
  · subst n; decide
  exact Nat.le_refl _

theorem short_step (n : Nat) : shortCube n ≤ shortCube (n+1) := by
  by_cases e : n+1=6
  · have : n=5 := by omega
    subst n
    decide
  exact Nat.le_trans (short_le n) (by simpa [shortCube,e] using cube_step n)

theorem short_minor {A : List (Col I)} (h : cubeCols A) (len : rs.length=A.length) :
    (minor (A.map Prod.fst) rs).natAbs ≤ shortCube A.length * product A := by
  unfold shortCube
  split
  · rename_i e
    apply from_signs h
    intro B s l
    exact sign_six s (l.trans e) (len.trans e)
  exact cube_minor h len

end Breakpoint.Tight
