import DtClose

namespace Fixed.Two

/-- The largest charge w has only the minus sign available. Charge one
    is impossible: 1 is free, and 3 can also be represented as 2^2-1.
    Thus the ranked list of possible positive charges begins w,w-1,w-1,...
    and ends at 2,2 (or just 2 if w=2). -/
def ticket (w : Nat) (t : Int) :=
  if t=2^(q w t)-1 then 2*(w-q w t) else 2*(w-q w t)-1

variable {w k : Nat} {t x y : Int} {l : List Int}

theorem large_q (a : Ask w t) (z : 0<q w t) : 2≤q w t := by
  by_cases e : q w t=1
  · have b := q_binary z
    rw [e] at b
    have m := a.big
    have eq : t=3 := by unfold Binary at b;rw [Int.pow_one] at b;omega
    have w2 : 2≤w := by
      by_cases u : w≤1
      · have := monotone u
        have := a.fit
        rw [Int.pow_one] at *
        omega
      omega
    have h := q_max (t:=t) (i:=2) (by rw [eq];right;decide) w2
    omega
  omega

theorem ticket_spec (a : Ask w t) (z : 0<q w t) :
    (ticket w t+1)/2+q w t=w ∧ ticket w t<2*w-3 ∧
    (ticket w t%2=0 → t=2^(q w t)-1) ∧ (ticket w t%2=1 → t=2^(q w t)+1) := by
  have hi := q_le w t
  have lo := large_q a z
  unfold ticket
  split
  · omega
  rename_i ne
  have eq := q_binary z
  have p : t=2^(q w t)+1 := eq.resolve_right ne
  have gap : q w t<w := by
    have f := a.fit
    by_cases g : q w t=w
    · rw [g] at p
      omega
    omega
  omega

theorem ticket_inj (a : Ask w x) (b : Ask w y) (p : 0<q w x) (r : 0<q w y)
    (e : ticket w x=ticket w y) : x=y := by
  obtain ⟨gx,_,mx,px⟩ := ticket_spec a p
  obtain ⟨gy,_,my,py⟩ := ticket_spec b r
  have u : q w x=q w y := by omega
  by_cases z : ticket w x%2=0
  · rw [mx z,my (by omega),u]
  rw [px (by omega),py (by omega),u]

theorem ticket_clean (d : l.Nodup) (a : ∀ t∈l, Ask w t) (p : ∀ t∈l, 0<q w t) :
    (l.map (ticket w)).Nodup :=
  List.pairwise_map.mpr (d.imp_of_mem (by
    intro x y mx my ne e
    exact ne (ticket_inj (a _ mx) (a _ my) (p _ mx) (p _ my) e)))

theorem seat_limit (d : l.Nodup) (a : ∀ t∈l, Ask w t) (p : ∀ t∈l, 0<q w t) :
    l.length≤2*w-3 := by
  have b := (ticket_clean d a p).length_le_of_subset (l₂:=List.range (2*w-3)) (by
    intro i m
    obtain ⟨t,u,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (ticket_spec (a _ u) (p _ u)).2.1)
  simpa using b

theorem late (d : l.Nodup) (a : ∀ t∈l, Ask w t) (p : ∀ t∈l, 0<q w t)
    (h : k<l.length) : ∃ t∈l, k≤ticket w t := by
  apply Classical.byContradiction
  intro no
  have b := (ticket_clean d a p).length_le_of_subset (l₂:=List.range k) (by
    intro i m
    obtain ⟨t,u,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (Nat.lt_of_not_le (fun eq => no ⟨t,u,eq⟩)))
  simp only [List.length_map,List.length_range] at b
  omega

def loss (k : Nat) := k*k/4

theorem loss_succ (k : Nat) : loss (k+1)=loss k+(k+1)/2 := by
  have e : ∃ n, k=2*n ∨ k=2*n+1 := ⟨k/2,by omega⟩
  obtain ⟨n,u⟩ := e
  have v : 2*n*(2*n)=4*(n*n) := by change 2*n*(2*n)=2*2*(n*n);ac_rfl
  rcases u with rfl|rfl <;>
    simp only [loss,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,v] <;> omega

theorem charge_ranked (d : l.Nodup) (a : ∀ t∈l, Ask w t) (p : ∀ t∈l, 0<q w t) :
    charge w l+loss l.length≤l.length*w := by
  suffices aux : ∀ k, l.length=k → charge w l+loss k≤k*w from aux _ rfl
  intro k
  induction k generalizing l with
  | zero =>
    intro len
    rw [List.eq_nil_of_length_eq_zero len]
    simp [charge,loss]
  | succ k ih =>
    intro len
    obtain ⟨t,m,r⟩ := late d a p (show k<l.length by omega)
    have lower := ih (d.erase t) (fun t b => a t (List.mem_of_mem_erase b))
      (fun t b => p t (List.mem_of_mem_erase b)) (by rw [List.length_erase_of_mem m];omega)
    have eq : charge w l=charge w (t::l.erase t) := sum_reorder ((List.perm_cons_erase m).map _)
    have := (ticket_spec (a t m) (p t m)).1
    rw [eq,charge_cons,loss_succ,Nat.succ_mul]
    omega

#print axioms charge_ranked
end Fixed.Two
