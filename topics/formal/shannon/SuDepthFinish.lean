import SuDepthFold

/-!
A simple dyadic prefix-tree argument. The second-smallest packet level
divides the remaining budget in whole units. Merging the two smallest
consumes two units. Their previous positive cost already forced those
two units to be available.
-/
namespace Shift.Positive

private theorem least {l : List Packet} (ne : l≠[]) :
    ∃ p r, l.Perm (p::r) ∧ ∀ q ∈ r, p.level ≤ q.level := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases hl : l=[]
    · subst l
      exact ⟨p,[],.refl _,by simp⟩
    obtain ⟨q,r,perm,min⟩ := ih hl
    by_cases h : p.level ≤ q.level
    · refine ⟨p,q::r,perm.cons p,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hr
      · exact h
      · exact Nat.le_trans h (min _ hr)
    · refine ⟨q,p::r,(perm.cons p).trans (List.Perm.swap _ _ _),?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hr
      · omega
      · exact min _ hr

private theorem divides {n : Nat} {l : List Packet}
    (le : ∀ p ∈ l, n ≤ p.level) : 2^n ∣ cash Packet.room l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [cash_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (le p (List.mem_cons_self ..)))
      (ih (fun q hq => le _ (List.mem_cons_of_mem _ hq)))

private theorem budget_step {d : Nat} {p q z : Packet} {r : List Packet}
    (h : cash Packet.room (p::q::r) ≤ 2^d)
    (min1 : p.level ≤ q.level) (min2 : ∀ x ∈ r, q.level ≤ x.level)
    (eq : z.level = max p.level q.level + 1) :
    cash Packet.room (z::r) ≤ 2^d := by
  have pos : 0 < 2^p.level := Nat.pow_pos (by decide)
  simp only [cash_cons,Packet.room] at h ⊢
  rw [eq,Nat.max_eq_right min1,Nat.pow_succ]
  have le : q.level ≤ d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  obtain ⟨m,hm⟩ := divides min2
  obtain ⟨n,hn⟩ := Nat.pow_dvd_pow 2 le
  have less : m+1<n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^q.level)
    rw [Nat.mul_succ]
    omega
  have enough := Nat.mul_le_mul_left (2^q.level) (show m+2≤n by omega)
  rw [Nat.mul_add] at enough
  omega

private theorem finish_aux {b d cap : Nat} {a : Plan} {l : List Packet}
    (fuel : Nat) (hf : l.length ≤ fuel)
    (ok : Timed cap a) (all : Bin b a l)
    (dist : (l.map Packet.pos).Nodup) (lim : cash Packet.raw l ≤ cap)
    (odd : cash Packet.raw l % 2 = 1) (budget : cash Packet.room l ≤ 2^d) :
    ∃ c : Plan, Timed cap c ∧ Ready c (cash Packet.raw l) d ∧
      c.length+1 ≤ a.length+l.length := by
  induction fuel generalizing a l with
  | zero =>
    have : l=[] := by simpa using hf
    simp [this] at odd
  | succ n ih =>
    have neu : l ≠ [] := by intro h; simp [h] at odd
    obtain ⟨p,s,perm,min1⟩ := least neu
    by_cases last : s=[]
    · subst s
      have av := all p (perm.mem_iff.mpr (List.mem_cons_self ..))
      have value : cash Packet.raw l = p.raw := by rw [cash_perm _ perm]; simp
      rw [value] at odd ⊢
      have room : cash Packet.room l = 2^p.level := by rw [cash_perm _ perm]; simp [Packet.room]
      rw [room] at budget
      have count := perm.length_eq
      exact ⟨a,ok,(av.exit odd).later ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp budget),
        by rw [count]; simp⟩
    obtain ⟨q,r,rest,min2⟩ := least last
    have pair := perm.trans (rest.cons p)
    have pq := min1 q (rest.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨row,z,h,bin,nd,_,val,lev⟩ := fold_step ok all dist lim pair
    have size := pair.length_eq
    simp only [List.length_cons] at size
    rw [cash_perm _ pair] at budget
    obtain ⟨c,okc,ready,price⟩ := ih (l:=z::r) (by rw [List.length_cons]; omega)
      h bin nd (by rw [val]; exact lim) (by rw [val]; exact odd) (budget_step budget pq min2 lev)
    rw [val] at ready
    simp only [List.length_cons] at price
    exact ⟨c,okc,ready,by omega⟩

theorem finish {b d cap : Nat} {a : Plan} {l : List Packet}
    (ok : Timed cap a) (all : Bin b a l)
    (dist : (l.map Packet.pos).Nodup) (lim : cash Packet.raw l ≤ cap)
    (odd : cash Packet.raw l % 2 = 1) (budget : cash Packet.room l ≤ 2^d) :
    ∃ c : Plan, Timed cap c ∧ Ready c (cash Packet.raw l) d ∧
      c.length+1 ≤ a.length+l.length :=
  finish_aux l.length (Nat.le_refl _) ok all dist lim odd budget

end Shift.Positive
