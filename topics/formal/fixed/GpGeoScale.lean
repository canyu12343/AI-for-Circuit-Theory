import GaAsk

namespace Fixed.Tri.Geo

abbrev Tier := Fin 7
def mark (a : Tier) := if a.val=0 then 0 else 3^(a.val-1)
def base (m : Nat) (a : Tier) := mark a * (4 * start m)
def coordinate (m t : Nat) (a : Tier) := base m a + 4*a.val*t*Q

/-- Tier zero has both the seed and position zero. Every higher tier
    has exactly one position, with a linear correction indexed by t. -/
def Spot (m t : Nat) (a : Tier) (x : Nat) :=
  x=coordinate m t a ∨ (a=0 ∧ x=p m t)

variable {m t u x y n : Nat} {a b f g : Tier}

theorem base_zero (m : Nat) : base m 0=0 := by simp [base,mark]

theorem coord_zero (m t : Nat) : coordinate m t 0=0 := by
  simp [coordinate,base_zero]

theorem indexed (h : x∈cal m t) : ∃ a : Tier, Spot m t a x := by
  simp only [cal,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,.inl (coord_zero m t).symm⟩
  · exact ⟨0,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨1,.inl rfl⟩
  · exact ⟨2,.inl rfl⟩
  · exact ⟨3,.inl rfl⟩
  · exact ⟨4,.inl rfl⟩
  · exact ⟨5,.inl rfl⟩
  exact ⟨6,.inl rfl⟩

theorem band (ht : t<4*m+15) (s : Spot m t a x) :
    base m a≤x ∧ x≤base m a+start m := by
  rcases s with rfl|⟨rfl,rfl⟩
  · have h := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 4 (show a.val≤6 by omega))
    have q : 4*a.val*t*Q≤start m := by
      unfold start B Q
      omega
    unfold coordinate
    omega
  rw [base_zero,Nat.zero_add]
  exact ⟨Nat.zero_le _,seed_le (op_range ht)⟩

theorem far_marks : ∀ i j : Tier, i<j → 2*mark i<mark j := by decide

theorem gap (h : a<b) : base m a+4*start m ≤ base m b := by
  have v : mark a < mark b := by have := far_marks _ _ h; omega
  have f := Nat.mul_le_mul_right (4*start m) v
  rw [Nat.succ_mul] at f
  exact f

private theorem comp (i j : Tier) : i<j ∨ j≤i := Nat.lt_or_ge i.val j.val

theorem key (h : a<b) (k : f<g)
    (eq : mark b-mark a = mark g-mark f) : a=f ∧ b=g := by
  have p := far_marks _ _ h
  have q := far_marks _ _ k
  have r : b=g := by
    rcases comp b g with l|l
    · have := far_marks _ _ l
      omega
    rcases comp g b with v|v
    · have := far_marks _ _ v
      omega
    exact Fin.ext (Nat.le_antisymm v l)
  subst g
  rcases comp a f with l|l
  · have := far_marks _ _ l
    omega
  rcases comp f a with v|v
  · have := far_marks _ _ v
    omega
  exact ⟨Fin.ext (Nat.le_antisymm v l),rfl⟩

theorem order (ht : t<4*m+15) (s : Spot m t a x) (v : Spot m t b (x+n)) (hn : 0<n) :
    a≤b := by
  rcases comp b a with h|h
  · have := gap (m:=m) h
    have := band ht s
    have := band ht v
    omega
  exact h

theorem unique_site (s : Spot m t a x) (ha : a≠0) : x=coordinate m t a :=
  s.resolve_right (fun h => ha h.1)

theorem range (ht : t<4*m+15) (s : Spot m t a x) (v : Spot m t b (x+n))
    (h : a<b) :
    let r := (mark b-mark a)*(4*start m)
    r≤n+start m ∧ n≤r+start m ∧ start m<n := by
  have r := gap (m:=m) h
  have p := band ht s
  have q := band ht v
  have z : mark a ≤ mark b := by have := far_marks _ _ h;omega
  have e : (mark b-mark a)*(4*start m)+base m a=base m b := by
    unfold base
    rw [←Nat.add_mul,Nat.sub_add_cancel z]
  have := start_pos m
  dsimp only
  omega

end Fixed.Tri.Geo
