import GtEndpoint
import GcLower

namespace Fixed.Tri.Sweep
open Build Ratios
variable {m i x y w r l : Nat} {f : Nat → Nat} {N : Net}

/-- The final pair consumes exactly the budget left by earlier pairs.
    This avoids any case split over how the previous pairs were ordered. -/
theorem score (h : i+1=m) (a : Allocated N m f) (q : Ahead m f i x)
    (paired : d m (f (2*i))+2*c=d m (f (2*i+1)) ∨
      d m (f (2*i+1))+2*c=d m (f (2*i))) : LastScore m i x f := by
  have st := ideal_step m i
  have total := a.full
  have idx : 2*m=2*(i+1) := by omega
  rw [idx,two_more] at total
  have u : rev m i=0 := by unfold rev; omega
  rw [pick,u,Nat.mul_zero] at st
  have p := (q.floor a (by omega)).1
  unfold Ahead at q
  unfold LastScore
  omega

theorem Audit.lower (g : Audit N m w r) (hm : 0<m) : Frontier m w r := by
  obtain ⟨f,a⟩ := allocate g.run g.has
  let i := m-1
  have hi : i<m := by unfold i;omega
  have last : i+1=m := by unfold i;omega
  obtain ⟨x,u,q,_⟩ := partial_chain g.run g.has a (Nat.le_of_lt hi)
  obtain ⟨z,v⟩ := one_gap (g.run.newY i hi)
  obtain ⟨y,t⟩ := one_gap (g.run.newX i hi)
  have p := (q.floor a (Nat.le_of_lt hi))
  have b := Fixed.Tri.step g.run g.has a hi u v t p.2
  by_cases sw : w<2*optimal m i
  · have large : 0<y := by
      have qa := d_small (a.small (2*i) (by omega))
      have qb := d_small (a.small (2*i+1) (by omega))
      have qc : c<B m := by unfold B c Q;omega
      have := b.penalty
      omega
    have fit := width_le t large (g.atX hi)
    have pair := (b.low (by omega)).2.2.1
    exact g.frontier a last u v t (score last a q pair)
  have cap := Tight.first_fits hm
  unfold Frontier
  unfold i at sw
  omega

/-- Signed integer grammar, unrestricted signs and even labels. -/
def Feasible (m w l r : Nat) : Prop := ∃ N : Net, N.Run (Syntax l r) m ∧
  N.Has m ∧ ∀ v, N.Hits m v → v.natAbs<2^w

theorem lower (hm : 0<m) (ok : Feasible m w l r) :
    optimal m m≤l ∧ Frontier m w r := by
  obtain ⟨N,g,h,s⟩ := ok
  have a := audit g h s
  refine ⟨?_,a.lower hm⟩
  obtain ⟨v,p,q,_⟩ := all_gaps a.run a.has (Nat.le_refl _)
  have b := Provide.first_le m m
  have t : Syntax l r 1 1 (N.X m) := by
    have x := g.newX (m-1) (by omega)
    rw [Nat.sub_add_cancel hm] at x
    exact x
  have pv : 3≤v := by unfold start B Q at b; omega
  exact Nat.le_trans p (cost_le q pv t)

theorem from_witness {w' l' r' : Nat}
    (h : Witness m w' l' r' N) (hw : w'≤w) (hl : l'≤l) (hr : r'≤r) : Feasible m w l r := by
  refine ⟨N,run_mono ?_ h.shifts,h.has,?_⟩
  · intro x y z g
    obtain ⟨a,b,p,q,t⟩ := g.law
    exact ⟨a,b,Nat.le_trans p hl,Nat.le_trans q hr,t⟩
  intro v hv
  exact Nat.lt_of_lt_of_le (h.store _ hv).2 (Nat.pow_le_pow_right (by decide) hw)

theorem upper (hm : 12≤m) (hl : optimal m m≤l) (h : Frontier m w r) : Feasible m w l r := by
  obtain ⟨p,q,t⟩ := h
  by_cases a : w<2*optimal m (m-1)
  · by_cases b : w<2*(optimal m (m-1)-c)
    · obtain ⟨_,g⟩ := tier2 hm
      exact from_witness g p hl (t b)
    obtain ⟨_,g⟩ := tier1 hm
    exact from_witness g (by omega) hl (q a)
  obtain ⟨_,g⟩ := tier0 hm
  exact from_witness g (by omega) hl (Nat.zero_le _)

/-- Exact projection onto all three hardware coordinates. -/
theorem exact_menu (hm : 12≤m) :
    Feasible m w l r ↔ optimal m m≤l ∧ Frontier m w r :=
  ⟨lower (by omega),fun h => upper hm h.1 h.2⟩

#print axioms Audit.lower
#print axioms exact_menu
end Fixed.Tri.Sweep
