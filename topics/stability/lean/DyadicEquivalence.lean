import DyadicRun

/-!
The reverse comparison is exact. A positive-odd Gap.Circuit can be replayed
on the unmodified integer labels in the rational semantics, including gates
whose sole nontrivial shift is on the output.
-/

namespace Breakpoint
open Gap RootThree

namespace Dyadic

def Equation (u v t : Int) : Prop :=
  ∃ a b : Rat, SignedPower a ∧ SignedPower b ∧ (t:Rat)=a*(u:Rat)+b*(v:Rat)

theorem equation_swap {u v t : Int} (e : Equation u v t) : Equation v u t := by
  obtain ⟨a,b,ha,hb,q⟩ := e
  exact ⟨b,a,hb,ha,q.trans (Rat.add_comm _ _)⟩

theorem equation_input {u v t : Int} (e : Sc u v t) : Equation u v t := by
  obtain ⟨d,_,h⟩ := e
  rcases h with p|p|p
  · refine ⟨2^d,-1,powNat d,neg one,?_⟩
    have z := congrArg (fun n : Int => (n:Rat)) p
    simp only [Rat.intCast_add,Rat.intCast_mul,cast_power] at z
    grind only
  · refine ⟨-(2^d),1,neg (powNat d),one,?_⟩
    have z := congrArg (fun n : Int => (n:Rat)) p
    simp only [Rat.intCast_sub,Rat.intCast_mul,cast_power] at z
    grind only
  · refine ⟨2^d,1,powNat d,one,?_⟩
    have z := congrArg (fun n : Int => (n:Rat)) p
    simp only [Rat.intCast_sub,Rat.intCast_mul,cast_power] at z
    grind only

theorem equation_output {u v t : Int} (e : Sc t u v) : Equation u v t := by
  obtain ⟨d,_,h⟩ := e
  obtain ⟨x,hx,ex⟩ := inverse (powNat d)
  have solve : ∀ n : Int, 2^d*t=n → (t:Rat)=x*(n:Rat) := by
    intro n he
    rw [← he,Rat.intCast_mul,cast_power,← Rat.mul_assoc,ex,Rat.one_mul]
  rcases h with p|p|p
  · refine ⟨x,x,hx,hx,?_⟩
    rw [solve _ p,Rat.intCast_add,Rat.mul_add]
  · refine ⟨x,-x,hx,neg hx,?_⟩
    rw [solve _ p,Rat.intCast_sub]
    grind only
  · refine ⟨-x,x,neg hx,hx,?_⟩
    rw [solve _ p,Rat.intCast_sub]
    grind only

theorem equation {u v t : Int} (e : Gate u v t) : Equation u v t := by
  rcases e with h|h|h
  · exact equation_input h
  · exact equation_swap (equation_input h)
  · exact equation_output h

def rationalList (w : List Int) : List Rat := w.map (fun t : Int => (t:Rat)) ++ [1]

theorem rationalList_mem {w : List Int} {u : Int} (h : u∈1::w) :
    (u:Rat)∈rationalList w := by
  rcases List.mem_cons.mp h with rfl|h
  · rw [Rat.intCast_one]
    exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem rationalList_length (w : List Int) : (rationalList w).length-1=w.length := by
  simp [rationalList]

end Dyadic

theorem RationalRun.ofCircuit {w : List Int} (c : Circuit w) :
    RationalRun (Dyadic.rationalList w) := by
  induction c with
  | root => exact .base
  | @push u v t w _ hu hv gate _ _ ih =>
    obtain ⟨a,b,ha,hb,eq⟩ := Dyadic.equation gate
    change RationalRun ((t:Rat)::Dyadic.rationalList w)
    rw [eq]
    exact .step ih (Dyadic.rationalList_mem hu) (Dyadic.rationalList_mem hv) ha hb

theorem RationalRun.cost_iff {T : List Int} {k : Nat}
    (good : ∀ t∈T, 0<t ∧ Gap.IsOdd t) :
    FreeCut.Cost T k ↔
      ∃ l : List Rat, RationalRun l ∧ (∀ t∈T, (t:Rat)∈l) ∧ l.length-1 ≤ k := by
  constructor
  · rintro ⟨w,c,outs,len⟩
    exact ⟨Dyadic.rationalList w,.ofCircuit c,fun x h => Dyadic.rationalList_mem (outs x h),
      by rw [Dyadic.rationalList_length]; exact len⟩
  · rintro ⟨l,r,outs,len⟩
    obtain ⟨w,c,hw,t⟩ := r.toCost good outs
    exact ⟨w,c,hw,Nat.le_trans t len⟩

theorem RationalRun.cost_iff_classes {T : List Int} {k : Nat}
    (good : ∀ t∈T, 0<t ∧ Gap.IsOdd t) :
    FreeCut.Cost T k ↔
      ∃ l : List Rat, RationalRun l ∧ (∀ t∈T, HasClass l t) ∧ l.length-1 ≤ k := by
  constructor
  · intro h
    obtain ⟨l,r,outs,len⟩ := (RationalRun.cost_iff good).mp h
    exact ⟨l,r,fun t ht => ⟨_,outs t ht,DyadicEq.refl _⟩,len⟩
  · rintro ⟨l,r,outs,len⟩
    obtain ⟨w,c,hw,t⟩ := r.toCostClasses good outs
    exact ⟨w,c,hw,Nat.le_trans t len⟩

end Breakpoint

#print axioms Breakpoint.RationalRun.ofCircuit
#print axioms Breakpoint.RationalRun.cost_iff
#print axioms Breakpoint.RationalRun.cost_iff_classes
