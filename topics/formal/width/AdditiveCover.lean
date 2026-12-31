import Factor
/- A linear-size additive cover of all exponents reached by shifting one auxiliary input. -/
namespace Gap

def Good (M a : Int) : Prop := 0 < a ∧ a < M ∧ IsOdd a
def Big (M a : Int) : Prop := 3*M < 4*a ∧ a < M
def target (M : Int) (r : Nat) : Int := M+1-2^r
def Sc (x y z : Int) : Prop :=
  ∃ q : Nat, 1 ≤ q ∧ (2^q*x=y+z ∨ 2^q*x=y-z ∨ 2^q*x=z-y)
def Gate (a b t : Int) : Prop := Sc a b t ∨ Sc b a t ∨ Sc t a b

theorem Sc.swap {x y z : Int} (s : Sc x y z) : Sc x z y := by
  obtain ⟨q,hq,e⟩ := s
  exact ⟨q,hq,by omega⟩

theorem Gate.swap {a b t : Int} (h : Gate a b t) : Gate b a t := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.swap)

/-- The shifted target must be doubled and equal the sum of its coarguments. -/
theorem Sc.big {x y z M : Int} (h : Sc x y z) (hx : Big M x)
    (hy : 0 < y ∧ y < M) (hz : 0 < z ∧ z < M) : 2*x=y+z := by
  obtain ⟨q,hq,e⟩ := h
  unfold Big at hx
  by_cases one : q=1
  · subst q
    simp only [Int.pow_one] at e
    omega
  · have two : 1 < q := by omega
    have he := Int.pow_lt_pow_of_lt (a:=2) (by decide) two
    rw [Int.pow_one] at he
    have h3 : 3 ≤ (2:Int)^q := by omega
    have f := Int.mul_le_mul_of_nonneg_right h3 (by omega : 0 ≤ x)
    omega

/-- Valuation dichotomy for a nonzero auxiliary and a signed shift. -/
theorem cases_val {a u C : Int} {r q : Nat} (ha : 0<a) (ho : IsOdd a)
    (sign : u=a ∨ u= -a) (hc : 0<C) (he : C=2^r+2^q*u) :
    r=ν C ∨ ν C=r+ν (a+1) ∨
    ∃ p : Nat, r=ν C+p ∧ (core C + a=2^p ∨ core C + (-a)=2^p) := by
  by_cases h : r<q
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt h
    have hv := one_odd.add_even d u
    have hf : ν C = r := (fact hc hv (p:=r) (by
      rw [show r+d+1=r+(d+1) by omega,Int.pow_add] at he
      grind)).1
    exact .inl hf.symm
  right
  by_cases equal : q=r
  · subst q
    have hu : u=a := by
      rcases sign with hpos|hneg
      · exact hpos
      · have h₁ := Int.mul_le_mul_of_nonneg_left (by omega : 1≤a)
          (by have hp : 0<(2:Int)^r := Int.pow_pos (by decide); omega : 0≤(2:Int)^r)
        rw [Int.mul_one] at h₁
        rw [hneg,Int.mul_neg] at he
        omega
    have hcf : C=2^r*(a+1) := by grind
    left
    rw [hcf]
    exact fact_shift (by omega) r
  right
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt (show q<r by omega)
  have hu : IsOdd u := by rcases sign with h|h <;> rw [h]; exact ho; exact ho.neg
  have hv := hu.add_even d 1
  have hf := fact hc hv (p:=q) (by
    rw [show q+d+1=q+(d+1) by omega,Int.pow_add] at he
    grind)
  exact ⟨d+1,by omega,by grind⟩

/-- The two sets have a combined size at most 7k. -/
theorem auxiliary_cover (M : Int) (H : List Int) (good : ∀ a ∈ H, Good M a) :
    ∃ V D : List Int, V.length ≤ 2*H.length ∧ D.length ≤ 5*H.length+1 ∧
      ∀ a ∈ H, ∀ b ∈ H, ∀ r : Nat, Sc a b (target M r) →
        ∃ v ∈ V, ∃ d ∈ D, v+d=(r:Int) := by
  let Cs := H.map (fun b => M+1+b) ++ H.map (fun b => M+1-b)
  let As := H ++ H.map (-·)
  obtain ⟨P,hlen,hp⟩ := power_sumset (Cs.map core) As
  let V := Cs.map (fun C => (ν C:Int))
  let D := 0::(H.map (fun a => -(ν (a+1):Int)) ++ P.map (fun p : Nat => (p:Int)))
  refine ⟨V,D,by simp [V,Cs]; omega,?_,?_⟩
  · simp [Cs,As] at hlen
    simp [D]
    omega
  intro a ha b hb r sc
  obtain ⟨q,hq,e⟩ := sc
  unfold target at e
  obtain ⟨ap,al,ao⟩ := good a ha
  obtain ⟨bp,bl,bo⟩ := good b hb
  have bs : M+1+b ∈ Cs := List.mem_append.mpr (.inl (List.mem_map_of_mem hb))
  have bd : M+1-b ∈ Cs := List.mem_append.mpr (.inr (List.mem_map_of_mem hb))
  have split : ∃ C ∈ Cs, 0<C ∧ ∃ u, (u=a ∨ u= -a) ∧ C=2^r+2^q*u := by
    rcases e with e|e|e
    · exact ⟨_,bs,by omega,a,.inl rfl,by omega⟩
    · exact ⟨_,bd,by omega,-a,.inr rfl,by grind⟩
    · exact ⟨_,bd,by omega,a,.inl rfl,by omega⟩
  obtain ⟨C,hC,pos,u,sign,eq⟩ := split
  refine ⟨(ν C:Int),List.mem_map_of_mem hC,?_⟩
  rcases cases_val ap ao sign pos eq with h|h|⟨p,ep,pp⟩
  · exact ⟨0,by simp [D],by omega⟩
  · exact ⟨-(ν (a+1):Int),List.mem_cons.mpr (.inr
      (List.mem_append.mpr (.inl (List.mem_map_of_mem ha)))),by omega⟩
  · have hpm : p ∈ P := by
      rcases pp with pp|pp
      · exact hp _ (List.mem_map_of_mem hC) a (List.mem_append.mpr (.inl ha)) p pp
      · exact hp _ (List.mem_map_of_mem hC) (-a)
          (List.mem_append.mpr (.inr (List.mem_map_of_mem ha))) p pp
    exact ⟨(p:Int),List.mem_cons.mpr (.inr
      (List.mem_append.mpr (.inr (List.mem_map_of_mem hpm)))),by omega⟩

#print axioms auxiliary_cover
end Gap
