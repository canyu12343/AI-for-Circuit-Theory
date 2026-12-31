import DtMetrics

namespace Fixed.Two
open Build Ratios

variable {P : Plan} {A : Labels} {ts : List Int} {w d : Nat} {x y z : Int}

/-- A finite width bound for every stored coefficient, including unused gates. -/
theorem stored (r : Run P A (Safe d)) (p : 0<d) (h : Hit P A z) :
    Odd z ∧ z.natAbs<2^(d+1) := by
  have cap : Odd z ∧ z≤2^d+1 := by
    rcases h with ⟨i,b,e⟩|⟨j,b,e⟩
    · subst z
      by_cases i0 : i=0
      · rw [i0,r.root]
        exact ⟨Odd.one,by have := pos d;omega⟩
      have a := r.first i (by omega) b
      exact ⟨a.real.out,a.mag⟩
    subst z
    have a := r.last j b
    exact ⟨a.real.out,a.mag⟩
  have u := monotone (show 1≤d from p)
  rw [Int.pow_one] at u
  have h1 : (z.natAbs:Int)=z := Int.natAbs_of_nonneg (Int.le_of_lt cap.1.pos)
  have h2 : (((2:Nat)^(d+1)):Int)=2^(d+1) := Int.natCast_pow 2 _
  rw [Int.pow_succ] at h2
  exact ⟨cap.1,by omega⟩

theorem Safe.physical (g : Safe d x y z) : Physical x y z := g.real.rule

theorem widen (h : Feasible P (Safe d) ts) {k : Nat} (le : d≤k) : Feasible P (Safe k) ts :=
  h.weaken (fun g => g.mono le)

/-- At most min(n-1,m) charges are needed, with n first-layer gates
    and m terminals. Neither distinct requests nor a placement are assumed. -/
theorem upper_top (a : ∀ t∈ts, Ask w t) (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+top w P.capacity ts)) ts := by
  obtain ⟨us,d,s,l,g⟩ := build a h
  exact widen g (Nat.add_le_add_left (top_max d s l w) _)

theorem upper_half (a : ∀ t∈ts, Ask w t) (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+top w ((P.K-1)/2) ts)) ts :=
  widen (upper_top a h) (Nat.add_le_add_left (top_mono P.half w ts) _)

/-- Exact charge formula. Both actual shifts, including the exact right
    shift, are at most D. The magnitudes have at most D+1 bits. -/
theorem upper (a : ∀ t∈ts, Ask w t) (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+charge w ts)) ts :=
  widen (upper_top a h) (Nat.add_le_add_left (top_full w P.capacity ts) _)

theorem upper_requests (a : ∀ t∈ts, Ask w t) (d : ts.Nodup) (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+min (ts.length*w) (w*(w+1)))) ts :=
  widen (upper a h) (Nat.add_le_add_left (charge_cap d w) _)

theorem upper_polynomial (a : ∀ t∈ts, Ask w t) (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+min (P.capacity*w) (w*(w+1)))) ts := by
  obtain ⟨us,d,_,l,g⟩ := build a h
  have q := charge_cap d w
  have t := Nat.mul_le_mul_right w l
  exact widen g (by omega)

theorem upper_K (a : ∀ t∈ts, Ask w t) (h : Feasible P Gate ts) :
    Feasible P (Safe (w+2+min (P.K*w) (w*(w+1)))) ts := by
  have t := Nat.mul_le_mul_right w (show P.capacity≤P.K by have := P.half;omega)
  exact widen (upper_polynomial a h) (by omega)

/-- Equivalence in the original signed integer syntax. Parent pairs
    are fixed throughout, and target occurrences are unconstrained. -/
theorem exact_physical (a : ∀ t∈ts, Ask w t) :
    Feasible P Physical ts ↔ Feasible P (Safe (w+2+top w P.capacity ts)) ts :=
  ⟨fun g => upper_top a (g.weaken physical_gate),fun g => g.weaken Safe.physical⟩

theorem exact_dyadic (a : ∀ t∈ts, Ask w t) :
    Feasible P Gate ts ↔ Feasible P (Safe (w+2+top w P.capacity ts)) ts :=
  ⟨upper_top a,fun g => g.weaken (fun h => h.real.gate)⟩

/-- Adding the unit request changes no feasibility question. -/
theorem with_unit {G : Rule} : Feasible P G (1::ts) ↔ Feasible P G ts := by
  constructor
  · rintro ⟨A,r,c⟩
    exact ⟨A,r,fun t m => c t (List.mem_cons.mpr (.inr m))⟩
  rintro ⟨A,r,c⟩
  refine ⟨A,r,?_⟩
  intro t h
  rcases List.mem_cons.mp h with rfl|m
  · exact .inl ⟨0,Nat.zero_le _,r.root⟩
  exact c t m

/-- One theorem for all simultaneous resource bounds. The label witness
    still realizes the same fixed predecessor pairs and covers all original
    requests. Endpoints include the input and any unused gates. -/
theorem bounded_physical (a : ∀ t∈ts, Ask w t) (h : Feasible P Physical ts) :
    let d := w+2+top w P.capacity ts
    ∃ A, Run P A (Hardware d) ∧ Covers P A ts ∧
      ∀ z, Hit P A z → Odd z ∧ z.natAbs<2^(d+1) := by
  obtain ⟨A,r,c⟩ := (exact_physical a).mp h
  exact ⟨A,r.hardware,c,fun _ m => stored r (by omega) m⟩

/-- Closed form depending only on w and K, without distinctness. -/
theorem bounded_K (a : ∀ t∈ts, Ask w t) (h : Feasible P Physical ts) :
    Feasible P (Hardware (w+2+envelope w ((P.K-1)/2))) ts :=
  (widen (upper_envelope a (h.weaken physical_gate))
    (Nat.add_le_add_left (envelope_mono P.half w) _)).hardware

/-- Width-only consequence: storage ≤ W²+W+1 bits and both shifts
    ≤ W²+W, on the same topology with the full terminal fill. -/
theorem bounded_square (w2 : 2≤w) (a : ∀ t∈ts, Ask w t) (h : Feasible P Physical ts) :
    Feasible P (Hardware (w*w+w)) ts :=
  (upper_square w2 a (h.weaken physical_gate)).hardware

#print axioms bounded_square
#print axioms bounded_K
#print axioms bounded_physical
#print axioms stored
#print axioms upper_top
#print axioms upper_half
#print axioms upper
#print axioms upper_requests
#print axioms upper_polynomial
#print axioms upper_K
#print axioms exact_physical
#print axioms exact_dyadic
end Fixed.Two
