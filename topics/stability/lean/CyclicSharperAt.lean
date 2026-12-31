import CyclicSharperSparse

/-!
Elementary binary valuations, including negative exponents.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
open Gap
variable {N L h k : Nat} {u : Vec Nat} {s t z : Int} {x y : Rat}

def At (x : Rat) (s : Int) := ∃ n : Int, IsOdd n ∧ x=tw s * (n:Rat)

theorem At.nonzero (v : At x s) : x≠0 := by
  obtain ⟨n,⟨m,hm⟩,rfl⟩ := v
  intro e
  have hv := Rat.intCast_eq_zero_iff.mp ((Rat.mul_eq_zero.mp e).resolve_left (tw_ne s))
  omega

theorem At.neg (v : At x s) : At (-x) s := by
  obtain ⟨n,odd,rfl⟩ := v
  exact ⟨-n,odd.neg,by rw [Rat.intCast_neg,Rat.mul_neg]⟩

theorem At.add (v : At x s) (w : At y t) (lt : s<t) : At (x+y) s := by
  obtain ⟨m,odd,rfl⟩ := v
  obtain ⟨n,_,rfl⟩ := w
  let p := (t-s-1).toNat
  have eq : t=s+((p+1 : Nat):Int) := by unfold p; omega
  refine ⟨_,odd.add_even p n,?_⟩
  rw [eq,tw_add,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
  unfold tw
  rw [Rat.zpow_natCast,Rat.mul_add,Rat.mul_assoc]

theorem At.unique (v : At x s) (w : At x t) : s=t := by
  have no : ∀ {a b}, At x a → At x b → ¬ a<b := by
    intro a b va vb lt
    exact (va.add vb.neg lt).nonzero (Rat.add_neg_cancel _)
  have := no v w
  have := no w v
  omega

theorem At.integer (n : Int) (nz : n≠0) : ∃ s, At (n:Rat) s := by
  have pos : ∀ i : Int, 0<i → ∃ s, At (i:Rat) s := by
    intro i hi
    obtain ⟨p,m,o⟩ := decomp i
    obtain ⟨odd,e⟩ := o hi
    refine ⟨p,m,odd,?_⟩
    rw [e,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,tw,Rat.zpow_natCast]
  by_cases h : 0<n
  · exact pos n h
  obtain ⟨s,hs⟩ := pos (-n) (by omega)
  exact ⟨s,by simpa [Rat.intCast_neg] using hs.neg⟩

theorem At.sign (v : At x s) (a : Mult) : At ((a.sign:Rat)*x) s := by
  rcases a.unit with e|e
  · simpa [e] using v
  · rw [e,Rat.intCast_neg,Rat.neg_mul,Rat.intCast_one,Rat.one_mul]
    exact v.neg

theorem At.shift (a : Mult) (one : a.b=1) (oz : IsOdd z) (s : Int) :
    At (a.rat s * (z:Rat)) s := by
  have g : At (tw s * (z:Rat)) s := ⟨_,oz,rfl⟩
  simpa only [Mult.rat,one,Int.one_mul,Rat.mul_assoc] using g.sign a

def Plain (N L : Nat) (u : Vec Nat) (h : Nat) (x : Rat) :=
  x=0 ∨ ∃ s, Source N L u h s ∧ At x s

theorem Plain.source (p : Plain N L u h x) (v : At x s) : Source N L u h s := by
  obtain ⟨t,d,w⟩ := p.resolve_left v.nonzero
  rw [v.unique w]
  exact d

theorem Plain.mono (p : Plain N L u h x) (m : h≤k) : Plain N L u k x := by
  rcases p with e|⟨t,d,v⟩
  · exact .inl e
  exact .inr ⟨t,d.mono m,v⟩

theorem Plain.new (p : Plain N L u h y) (v : At x (u h))
    (fresh : ¬ Source N L u h (u h)) :
    Plain N L u (h+1) (x+y) := by
  have old : Source N L u (h+1) (u h) := .inl ⟨h,by omega,rfl⟩
  rcases p with rfl|⟨t,d,w⟩
  · exact .inr ⟨_,old,by rw [Rat.add_zero]; exact v⟩
  have ne : t≠u h := fun e => fresh (e ▸ d)
  by_cases lt : t<u h
  · rw [Rat.add_comm]
    exact .inr ⟨_,d.mono (by omega),w.add v lt⟩
  exact .inr ⟨_,old,v.add w (by omega)⟩

theorem Plain.twice (N h : Nat) (u : Vec Nat) (pos : 0<L) (oz : IsOdd z)
    (a b : Mult) : Plain N L u h ((a.sign:Rat)*z+(b.sign:Rat)*z) := by
  by_cases e : a.sign=b.sign
  · have base : At ((z:Rat)+z) 1 := by
      refine ⟨z,oz,?_⟩
      rw [tw,Rat.zpow_one]
      grind only
    have src : Source N L u h 1 := .inr ⟨0,by simp,by rw [Int.mul_zero]; omega⟩
    exact .inr ⟨_,src,by rw [e,← Rat.mul_add]; exact base.sign b⟩
  · have eq : a.sign= -b.sign := by
      have := a.unit
      have := b.unit
      omega
    left
    rw [eq,Rat.intCast_neg,Rat.neg_mul]
    grind only

end Breakpoint.Sharper
