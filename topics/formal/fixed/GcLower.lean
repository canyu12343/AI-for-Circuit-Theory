import GcNext

namespace Fixed.Tri
open Low Ratios Provide

variable {m i x y : Nat} {N : Net} {f : Nat → Nat}

def Ahead (m : Nat) (f : Nat → Nat) (i x : Nat) :=
  2*optimal m i+ideal m (2*i) ≤ 2*x+used m f (2*i)

theorem Ahead.floor (h : Ahead m f i x) (a : Allocated N m f) (hi : i≤m) :
    optimal m i≤x ∧ 4*B m<x := by
  have p := a.le (n:=2*i) (by omega)
  have b:=first_le m i
  unfold start at b
  have := B_pos m
  unfold Ahead at h
  omega

theorem advance (hi : i<m) (a : Allocated N m f)
    (u : Ahead m f i x)
    (p : 4*x ≤ 2*y+d m (f (2*i))+d m (f (2*i+1))+2*c) :
    Ahead m f (i+1) y ∧ (optimal m (i+1)=y → y≤2*x) := by
  have u1:=(u.floor a (Nat.le_of_lt hi)).1
  have z:=ideal_step m i
  have k:=first_le m i
  unfold start at k
  have q:=pick_le m i
  unfold Ahead at u ⊢
  rw [op_step,two_more]
  omega

theorem partial_chain (g : N.Run Gate m) (ok : N.Has m) (a : Allocated N m f)
    (hi : i≤m) :
    ∃ x, Width (N.X i) x ∧ Ahead m f i x ∧ (optimal m i=x → Dyadic (N.X i) (F x)) := by
  induction i with
  | zero =>
    have x := a.names.2.2.1
    rw [g.beginX]
    exact ⟨start m,F_width x,by simp [Ahead,used,ideal,bill,op_zero],fun _=>x⟩
  | succ i ih =>
    obtain ⟨x,r,p,_⟩:=ih (by omega)
    obtain ⟨z,w⟩:=one_gap (g.newY i hi)
    obtain ⟨y,s⟩:=one_gap (g.newX i hi)
    have u:= step g ok a hi r w s (p.floor a (by omega)).2
    obtain ⟨v,t⟩:=advance hi a p u.penalty
    exact ⟨y,s,v,fun h=>(u.low (t h)).2.2.2⟩

theorem all_gaps (g : N.Run Gate m) (ok : N.Has m) (hi : i≤m) :
    ∃ x, optimal m i≤x ∧ Width (N.X i) x ∧ (optimal m i=x → Dyadic (N.X i) (F x)) := by
  obtain ⟨_,a⟩ := allocate g ok
  obtain ⟨x,p,q,v⟩ := partial_chain g ok a hi
  exact ⟨x,(q.floor a hi).1,p,v⟩

#print axioms all_gaps
end Fixed.Tri
