import DyadicGate

/-!
Compile a rational program into a genuine positive-odd Gap.Circuit.
Only a previously absent nonzero signed-shift class incurs a gate.
-/

namespace Breakpoint
open RootThree Gap

def Shown (w : List Int) (x : Rat) : Prop :=
  x = 0 ∨ ∃ t ∈ 1::w, DyadicEq x (t:Rat)

def HasClass (l : List Rat) (t : Int) : Prop :=
  ∃ x∈l, DyadicEq x (t:Rat)

/-- The realization records both directions, so no extra classes or
duplicate labels can be silently introduced by compilation. -/
structure Realization (l : List Rat) (w : List Int) : Prop where
  circuit : Circuit w
  nodup : (1::w).Nodup
  length : w.length+1 ≤ l.length
  covers : ∀ x∈l, Shown w x
  origin : ∀ t∈1::w, HasClass l t

namespace Realization

variable {l : List Rat} {w : List Int}

theorem good (p : Realization l w) {t : Int} (ht : t∈1::w) :
    0<t ∧ IsOdd t := by
  rcases List.mem_cons.mp ht with rfl|h
  · exact ⟨by decide,one_odd⟩
  · exact p.circuit.good t h

theorem available (p : Realization l w) {t : Int} (pt : 0<t) (ot : IsOdd t)
    (out : HasClass l t) : t∈1::w := by
  obtain ⟨x,hx,ex⟩ := out
  have nz : x≠0 := ex.nz (by rw [Ne, Rat.intCast_eq_zero_iff]; omega)
  obtain ⟨u,hu,eu⟩ := (p.covers x hx).resolve_left nz
  obtain ⟨pu,ou⟩ := p.good hu
  have e := (ex.symm.trans eu).odd pt pu ot ou
  rw [e]
  exact hu

theorem exact_classes (p : Realization l w) (t : Int) :
    t∈1::w ↔ 0<t ∧ IsOdd t ∧ HasClass l t := by
  constructor
  · intro ht
    exact ⟨(p.good ht).1,(p.good ht).2,p.origin t ht⟩
  · rintro ⟨pt,ot,ht⟩
    exact p.available pt ot ht

theorem base : Realization [1] [] := by
  refine ⟨.root,by simp,by simp,?_,?_⟩
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact .inr ⟨1,List.mem_cons_self,by rw [Rat.intCast_ofNat]; exact DyadicEq.refl _⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨1,List.mem_cons_self,by rw [Rat.intCast_ofNat]; exact DyadicEq.refl _⟩

theorem skip (p : Realization l w) {z : Rat} (hz : Shown w z) :
    Realization (z::l) w := by
  refine ⟨p.circuit,p.nodup,?_,?_,?_⟩
  · have h := p.length
    rw [List.length_cons]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hz
    · exact p.covers x h
  · intro t ht
    obtain ⟨x,hx,ex⟩ := p.origin t ht
    exact ⟨x,List.mem_cons_of_mem _ hx,ex⟩

theorem push (p : Realization l w) {u v t : Int} {z : Rat}
    (hu : u∈1::w) (hv : v∈1::w)
    (pt : 0<t) (ot : IsOdd t) (g : Gate u v t)
    (et : DyadicEq z (t:Rat)) (new : t∉1::w) :
    Realization (z::l) (t::w) := by
  refine ⟨.push p.circuit hu hv g pt ot,?_,?_,?_,?_⟩
  · obtain ⟨n1,nd⟩ := List.nodup_cons.mp p.nodup
    simp only [List.mem_cons, not_or] at new
    exact List.nodup_cons.mpr ⟨fun h =>
      (List.mem_cons.mp h).elim (fun e => new.1 e.symm) n1, List.nodup_cons.mpr ⟨new.2,nd⟩⟩
  · have h := p.length
    rw [List.length_cons,List.length_cons]
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with e|h
    · exact .inr ⟨t, List.mem_cons_of_mem 1 List.mem_cons_self, e.symm ▸ et⟩
    · rcases p.covers x h with x₀|⟨a,ha,ex⟩
      · exact .inl x₀
      · refine .inr ⟨a,?_,ex⟩
        simp only [List.mem_cons] at ha ⊢
        exact ha.imp_right (fun e => .inr e)
  · intro a ha
    by_cases e : a=t
    · rw [e]
      exact ⟨z,List.mem_cons_self,et⟩
    have hm : a∈1::w := by
      simp only [List.mem_cons] at ha ⊢
      exact ha.imp_right (fun s => s.resolve_left e)
    obtain ⟨x,hx,ex⟩ := p.origin a hm
    exact ⟨x,List.mem_cons_of_mem _ hx,ex⟩

theorem extend (p : Realization l w) {x y a b : Rat}
    (hx : x∈l) (hy : y∈l) (ha : SignedPower a) (hb : SignedPower b) :
    ∃ w', Realization ((a*x+b*y)::l) w' := by
  by_cases hz : Shown w (a*x+b*y)
  · exact ⟨w,p.skip hz⟩
  have nz : a*x+b*y ≠ 0 := fun h => hz (.inl h)
  have alive : ∀ r s c d : Rat, r=0 → s∈l → SignedPower d → Shown w (c*r+d*s) := by
    intro r s c d hr hs hd
    rw [hr,Rat.mul_zero,Rat.zero_add]
    rcases p.covers s hs with s₀|⟨v,hv,ev⟩
    · exact .inl (by rw [s₀,Rat.mul_zero])
    · exact .inr ⟨v,hv,ev.scale hd⟩
  have nx : x ≠ 0 := fun e => hz (alive x y a b e hy hb)
  have ny : y ≠ 0 := fun e => hz (by rw [Rat.add_comm]; exact alive y x b a e hx ha)
  obtain ⟨u,hu,eu⟩ := (p.covers x hx).resolve_left nx
  obtain ⟨v,hv,ev⟩ := (p.covers y hy).resolve_left ny
  obtain ⟨pu,ou⟩ := p.good hu
  obtain ⟨pv,ov⟩ := p.good hv
  obtain ⟨t,pt,ot,gt,et⟩ := Dyadic.represented_gate ha hb pu pv ou ov eu ev nz
  have nt : t∉1::w := fun h => hz (.inr ⟨t,h,et⟩)
  exact ⟨t::w,p.push hu hv pt ot gt et nt⟩

end Realization

namespace RationalRun

variable {l : List Rat} {T : List Int}

theorem compile (run : RationalRun l) : ∃ w, Realization l w := by
  induction run with
  | base => exact ⟨[],Realization.base⟩
  | step _ hx hy ha hb ih =>
    obtain ⟨w,p⟩ := ih
    exact p.extend hx hy ha hb

/-- Every requested positive odd target may occur up to a signed shift. -/
theorem toCostClasses (run : RationalRun l)
    (good : ∀ t∈T, 0<t ∧ Gap.IsOdd t)
    (outs : ∀ t∈T, HasClass l t) : FreeCut.Cost T (l.length-1) := by
  obtain ⟨w,p⟩ := run.compile
  refine ⟨w,p.circuit,?_,?_⟩
  · intro t ht
    exact p.available (good t ht).1 (good t ht).2 (outs t ht)
  · have h := p.length
    omega

theorem toCostScaled (run : RationalRun l)
    (good : ∀ t∈T, 0<t ∧ Gap.IsOdd t)
    (outs : ∀ t∈T, ∃ a : Rat, SignedPower a ∧ a*(t:Rat)∈l) :
    FreeCut.Cost T (l.length-1) := by
  apply run.toCostClasses good
  intro t ht
  obtain ⟨a,ha,h⟩ := outs t ht
  exact ⟨_,h,a,ha,rfl⟩

theorem toCostFromScale (run : RationalRun l)
    (good : ∀ t∈T, 0<t ∧ Gap.IsOdd t)
    (outs : ∀ t∈T, ∃ x∈l, ∃ a : Rat, SignedPower a ∧ (t:Rat)=a*x) :
    FreeCut.Cost T (l.length-1) := by
  apply run.toCostClasses good
  intro t ht
  obtain ⟨x,hx,h⟩ := outs t ht
  exact ⟨x,hx,DyadicEq.symm h⟩

theorem toCost (run : RationalRun l)
    (good : ∀ t∈T, 0<t ∧ Gap.IsOdd t)
    (outs : ∀ t∈T, (t:Rat)∈l) :
    FreeCut.Cost T (l.length-1) := by
  apply run.toCostClasses good
  exact fun t h => ⟨_,outs t h,DyadicEq.refl _⟩

end RationalRun
end Breakpoint

#print axioms Breakpoint.RationalRun.compile
#print axioms Breakpoint.RationalRun.toCost
#print axioms Breakpoint.RationalRun.toCostClasses
#print axioms Breakpoint.RationalRun.toCostScaled
#print axioms Breakpoint.RationalRun.toCostFromScale
