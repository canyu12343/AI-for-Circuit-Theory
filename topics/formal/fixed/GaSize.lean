import GaTrans
import GpGeo

namespace Fixed.Tri
open Low Ratios
variable {m a t j b : Nat}
abbrev Slots (m : Nat) := Fin (4*m+15)

def base (a : Nat) : Nat :=
  if a=0 then 0 else if a=1 then 7 else if a=2 then 12 else 15+2*(a-3)
def count (a : Nat) : Nat :=
  if a=0 then 7 else if a=1 then 5 else if a=2 then 3 else 2

theorem pair_len (a : Nat) : 2≤count a := by
  unfold count
  repeat' split
  all_goals omega

theorem base_bound (h : a<2*m+3) : base a+count a ≤ 4*m+15 := by
  unfold base count
  repeat' split
  all_goals omega
theorem index (e : j<count a) : owner (base a+j)=a := by
  unfold base owner;unfold count at e
  repeat' first | split at e | split
  all_goals omega

theorem own (t : Nat) :
    base (owner t) ≤ t ∧ t < base (owner t)+count (owner t) := by
  unfold owner
  split
  · simp [base,count];omega
  split
  · simp [base,count];omega
  split
  · simp [base,count];omega
  simp [base,count];omega

theorem owner_seed (ha : a<2*m+3) (hb : b<2*m+3)
    (e : seed m a=seed m b) : a=b := by
  simp only [seed,g₁,g₂,h,start,B,Q] at e
  repeat' split at e
  all_goals omega

theorem bounded_card {n k : Nat} (f : Fin n → Fin k) (h : Function.Injective f) : n≤k := by
  have nd : ((List.finRange n).map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (h eq)) (List.nodup_finRange n))
  have t := nd.length_le_of_subset (l₂:=List.finRange k) (fun x _=>List.mem_finRange x)
  simpa using t

end Fixed.Tri
