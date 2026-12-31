import SkMerge
namespace Single.Plus

/-- A pair of terms at positions base and base+gap. -/
structure Seed where
  base : Nat
  gap : Nat

def Seed.bits (s : Seed) := [s.base, s.base+s.gap]
def Seed.piece (s : Seed) : Piece := ⟨s.base, dot s.gap + 1⟩
def expand (xs : List Seed) := xs.flatMap Seed.bits

theorem expand_len (xs : List Seed) : (expand xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change (s.base :: (s.base+s.gap) :: expand xs).length = _
    simp only [List.length_cons]
    omega

theorem expand_total (xs : List Seed) :
    total (xs.map Seed.piece) = ds (expand xs) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    change dot s.base * (dot s.gap + 1) + total (xs.map Seed.piece) =
      dot s.base + (dot (s.base+s.gap) + ds (expand xs))
    rw [ih,Dyadic.dot_add,Int.mul_add,Int.mul_one]
    omega

theorem expand_zero {xs : List Seed} (h : 0 ∈ expand xs) :
    AtZero (xs.map Seed.piece) := by
  obtain ⟨s,m,z⟩ := List.mem_flatMap.mp h
  simp [Seed.bits] at z
  refine ⟨s.piece,List.mem_map.mpr ⟨s,m,rfl⟩,?_⟩
  change s.base = 0
  omega

theorem bank (gaps : List Nat) :
    ∃ c : Circuit gaps.length, Synchronous c ∧
    ∀ i ∈ gaps, Ready c 1 (dot i + 1) := by
  induction gaps with
  | nil => exact ⟨input,start,by simp⟩
  | cons i r ih =>
    obtain ⟨c,hc,other⟩ := ih
    obtain ⟨d,hd,f,u⟩ := step hc (unit c) (unit c) i
    refine ⟨d,hd,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · simpa using u
    · exact f _ _ (other j m)

theorem assemble {t : List Nat} {xs : List Seed} {k : Nat} {gaps : List Nat}
    (z : 0 ∈ t) (pow : t.length = 2^(k+1)) (rep : t.Perm (expand xs))
    (space : ∀ x ∈ xs, x.gap ∈ gaps) :
    ∃ n, n+1 = gaps.length + xs.length ∧
      ∃ c : Circuit n, Synchronous c ∧ Ready c (k+1) (ds t) := by
  have len := rep.length_eq
  rw [expand_len] at len
  rw [Nat.pow_succ] at pow
  have sz : (xs.map Seed.piece).length = 2^k := by rw [List.length_map]; omega
  obtain ⟨c,hc,a⟩ := bank gaps
  have ready : ∀ y ∈ xs.map Seed.piece, Ready c 1 y.val := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact a _ (space x hx)
  obtain ⟨n,b,d,hd,_,p,out,sm,oz⟩ := balanced sz hc ready
  have eq := oz (expand_zero (rep.subset z))
  rw [Piece.mass,eq,expand_total,←Digits.ds_perm rep] at sm
  have pv : p.val = ds t := by simpa [dot] using sm
  rw [List.length_map] at b
  rw [pv,Nat.add_comm] at out
  exact ⟨n,b,d,hd,out⟩

#print axioms assemble
end Single.Plus
