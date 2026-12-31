import GcAllocated
import GpReverse
namespace Fixed.Tri
open Ratios Low Provide
variable {m n i j : Nat} {N : Net} {L K : List Nat} {f : Nat → Nat}

def bill (m : Nat) (L : List Nat) := (L.map (d m)).sum
def used (m : Nat) (f : Nat → Nat) (n : Nat) := bill m ((List.range n).map f)
def ideal (m n : Nat) := used m (turn m) n

theorem bill_sum (m : Nat) (p : L.Perm K) : bill m L=bill m K := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    simp only [bill,List.map_cons,List.sum_cons] at ih ⊢;rw [ih]
  | swap a b l =>
    simp only [bill,List.map_cons,List.sum_cons];omega
  | trans _ _ ih jh => exact ih.trans jh

theorem used_next (m n : Nat) (f) :
    used m f (n+1)=used m f n+d m (f n) := by
  simp [used,bill,List.range_succ]

theorem two_more (m i : Nat) (f) :
    used m f (2*(i+1))=used m f (2*i)+d m (f (2*i))+d m (f (2*i+1)) := by
  rw [show 2*(i+1)=2*i+1+1 by omega,used_next,used_next]

theorem ideal_step (m i : Nat) :
    ideal m (2*(i+1))+2*c=ideal m (2*i)+2*pick m i := by
  unfold ideal
  rw [two_more]
  have x := gap_pair m (rev m i)
  have q : turn m (2*i)=2*rev m i := by unfold turn rev;omega
  have t : turn m (2*i+1)=2*rev m i+1 := by unfold turn rev;omega
  rw [q,t]
  unfold pick
  omega

theorem decreases (hn : n<2*m) (hj : j<2*m) (le : n≤turn m j) :
    d m j≤d m (turn m n) := by
  unfold turn rev at le ⊢
  unfold d Q;omega

theorem max_bill (nd : L.Nodup) (b : ∀ a∈L,a<2*m) (n : Nat) (len : L.length=n) :
    bill m L≤ideal m n := by
  induction n generalizing L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero len
    subst L;exact Nat.le_refl _
  | succ n ih =>
    have nd' : (L.map (turn m)).Nodup := List.pairwise_map.mpr
      (nd.imp_of_mem (by
        intro i j hi hj ne eq
        exact ne ((turn_back (b i hi)).symm.trans
          ((congrArg (turn m) eq).trans (turn_back (b j hj))))))
    have room := nd.length_le_of_subset (l₂:=List.range (2*m)) (by
      intro t mt;exact List.mem_range.mpr (b _ mt))
    rw [List.length_range] at room
    have get : ∃ a∈L,n≤turn m a := by
      apply Classical.byContradiction;intro no
      have u:=nd'.length_le_of_subset (l₂:=List.range n) (by
        intro i k
        obtain ⟨a,q,rfl⟩:=List.mem_map.mp k
        exact List.mem_range.mpr (Nat.lt_of_not_le (fun e=>no ⟨a,q,e⟩)))
      simp [len] at u
      omega
    obtain ⟨a,q,k⟩:=get
    have y := ih (L:=L.erase a) (nd.erase _) (fun t mt=>b t (List.mem_of_mem_erase mt))
      (by rw [List.length_erase_of_mem q,len];omega)
    have a1:=decreases (by omega) (b a q) k
    rw [bill_sum _ (List.perm_cons_erase q)]
    unfold ideal at y ⊢
    rw [used_next]
    change d m a+bill m (L.erase a)≤_
    omega
end Fixed.Tri
