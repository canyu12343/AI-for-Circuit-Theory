import FgSigned

namespace Fixed.Low
open Ratios
open Single (ss)

def Far (t : List Nat) : Prop :=
  t.Pairwise (fun i j => i+2≤j ∨ j+2≤i)

variable {x y z : Int} {u v t : List Nat} {n k a b : Nat}

theorem Far.perm (p : Far u) (q : u.Perm v) : Far v :=
  q.pairwise p (fun h => h.symm)

theorem Far.translate (p : Far t) (i : Nat) : Far (t.map (·+i)) :=
  List.pairwise_map.mpr (List.Pairwise.imp (by intros;omega) p)

def Pieces (w : Digits) (k : Nat) := w.map (fun p => p.2-k)

private theorem subset_score {s : Digits} {k : Nat} (m : s ⊆ t.map (fun i => (true,i+k))) :
    ss s = 2^k*binary (Pieces s k) := by
  induction s with
  | nil => simp [ss,Pieces,binary]
  | cons a s ih =>
    obtain ⟨h1,h2⟩ := List.cons_subset.mp m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
    rw [Single.Digits.ss_cons,ih h2,Pieces,Pieces,List.map_cons,binary_cons,Int.mul_add]
    simp only [Single.dot,ite_true,Nat.add_sub_cancel,Int.pow_add]
    rw [Int.mul_comm ((2:Int)^i)]

theorem rigid {w : Digits} (p : Far t) (sz : w.length ≤ t.length)
    (v : ss w=2^k*binary t) :
    (Pieces w k).Perm t ∧ ∀ s : Digits, s ⊆ w → ss s=2^k*binary (Pieces s k) := by
  rw [←binary_shift] at v
  have h := Single.rigid_two (p.translate k) v (by simpa using sz)
  simp only [List.map_map,Function.comp_def] at h
  refine ⟨?_,fun s m => subset_score (List.Subset.trans m h.subset)⟩
  have a := h.map (fun j => j.2-k)
  simpa [Pieces,Function.comp_def] using a

theorem Few.enough (h : Few x n) (p : Far t) (v : Dyadic x (binary t)) :
    t.length ≤ n := by
  obtain ⟨l,rfl,g⟩ := h
  obtain ⟨s,r,e⟩ := g.rev.thenEq v
  let d := r.sign
  let f : Shift := ⟨d,0⟩
  have h0 : f.weight*r.weight=2^r.n := by
    by_cases h1 : r.sign=true <;> simp [Shift.weight,f,d,h1]
  have h1 : ss (shiftBy (f.times s) l) = 2^r.n*binary t := by
    rw [sum_shift,Shift.act,Int.mul_assoc,e,←Int.mul_assoc,h0]
  rw [←binary_shift] at h1
  simpa [shiftBy] using Single.weight_two (p.translate r.n) h1

/-- In a saturated expansion every internal integer in a chosen
    split represents precisely its share of the full target support. -/
theorem split (p : Far t) (ht : t.length=a+b) (v : Dyadic z (binary t))
    (g : Gate x y z) (hx : Few x a) (hy : Few y b) :
    ∃ l r : List Nat, (l++r).Perm t ∧ l.length=a ∧ r.length=b ∧
      Dyadic x (binary l) ∧ Dyadic y (binary r) := by
  obtain ⟨l,rfl,h1⟩ := hx
  obtain ⟨r,rfl,h2⟩ := hy
  obtain ⟨s,q,k,e⟩ := (g.transfer h1 h2 v).scalePos
  rw [←sum_shift,←sum_shift,←sum_append] at e
  obtain ⟨pp,scores⟩ := rigid p (by simp [shiftBy,ht]) e
  refine ⟨Pieces (shiftBy s l) k,Pieces (shiftBy q r) k,?_,
    by simp [Pieces,shiftBy],by simp [Pieces,shiftBy],h1.thenEq ?_,h2.thenEq ?_⟩
  · simpa only [Pieces,List.map_append] using pp
  · exact ⟨s,⟨true,k⟩,by rw [←sum_shift];exact scores _ (List.subset_append_left _ _)⟩
  · exact ⟨q,⟨true,k⟩,by rw [←sum_shift];exact scores _ (List.subset_append_right _ _)⟩
end Fixed.Low
