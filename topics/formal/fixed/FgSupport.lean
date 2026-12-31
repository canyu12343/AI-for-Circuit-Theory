import FgSlice

namespace Fixed.Low
open Ratios
variable {s t u : List Nat} {x y z : Int} {a b n : Nat}

def colored (l : List Nat) : Digits := l.map (fun i => (true,i))

theorem colored_sum (l : List Nat) : Single.ss (colored l)=binary l := by
  simp [Single.ss,colored,binary,Function.comp_def,Single.dot]

theorem binary_perm (h : s.Perm t) : binary s=binary t :=
  Single.Digits.ds_perm h

theorem thin {l : List Nat} (q : Dyadic x (binary l)) : Few x l.length :=
  ⟨colored l,by simp [colored],by rwa [colored_sum]⟩

theorem translate (h : Dyadic (binary s) (binary t)) :
    ∃ a b : Nat, binary (s.map (·+a))=binary (t.map (·+b)) := by
  obtain ⟨p,q,e⟩ := h
  refine ⟨p.n,q.n,?_⟩
  rw [binary_shift,binary_shift]
  have lp := Int.mul_nonneg (Int.pow_nonneg (m:=p.n) (by decide : (0:Int)≤2)) (binary_nonneg s)
  have rp := Int.mul_nonneg (Int.pow_nonneg (m:=q.n) (by decide : (0:Int)≤2)) (binary_nonneg t)
  unfold Shift.weight at e
  split at e <;> split at e <;> (try simp only [Int.neg_mul] at e) <;> omega

theorem matchLists (p : Far s) (q : Far t) (h : Dyadic (binary s) (binary t)) :
    ∃ a b : Nat, (s.map (·+a)).Perm (t.map (·+b)) := by
  have l := (thin (Dyadic.same (binary s))).enough q h
  have r := (thin (Dyadic.same (binary t))).enough p h.rev
  obtain ⟨a,b,e⟩ := translate h
  have m := Single.rigid_two (q.translate b)
    ((colored_sum _).trans e) (by simp [colored];omega)
  have eq := m.map Prod.snd
  exact ⟨a,b,by simpa [colored,Function.comp_def] using eq⟩

structure Part (B : List Nat) (x : Int) (n : Nat) where
  bits : List Nat
  far : Far bits
  mem : bits ⊆ B
  size : bits.length=n
  val : Dyadic x (binary bits)

namespace Part
variable {B : List Nat}

def whole (p : Far t) (e : binary t=x) (h : t.length=n) : Part t x n :=
  ⟨t,p,List.Subset.refl _,h,by rw [e];exact Dyadic.same _⟩

theorem cut (f : Part B z (a+b)) (g : Gate x y z) (hx : Few x a) (hy : Few y b) :
    ∃ (l : Part B x a) (r : Part B y b),
      (l.bits++r.bits).Perm f.bits := by
  obtain ⟨l,r,p,n,m,h,j⟩ := Low.split f.far f.size f.val g hx hy
  have q := List.pairwise_append.mp (f.far.perm p.symm)
  have s : l++r ⊆ B := List.Subset.trans p.subset f.mem
  exact ⟨⟨l,q.1,List.Subset.trans (List.subset_append_left _ _) s,n,h⟩,
    ⟨r,q.2.1,List.Subset.trans (List.subset_append_right _ _) s,m,j⟩,p⟩

theorem off {l r : List Nat} (f : Part B z n)
    (p : (l++r).Perm f.bits) (i : Nat) (m : i∈l) : i ∉ r := by
  intro bad
  have := (List.pairwise_append.mp (f.far.perm p.symm)).2.2 i m i bad
  omega

theorem inherit {l r : List Nat} (p : (l++r).Perm s) : l ⊆ s ∧ r ⊆ s :=
  ⟨List.Subset.trans (List.subset_append_left _ _) p.subset,
   List.Subset.trans (List.subset_append_right _ _) p.subset⟩
end Part
end Fixed.Low
