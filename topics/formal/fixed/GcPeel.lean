import GcWheel
namespace Fixed.Tri
open Low Ratios
open Single (ss dot)
variable {w l r : Digits} {k : Int}

theorem space (f : Dig → Int) (a : Int) (xs : Digits) :
    ∃ b : Int, a ≤ b ∧ b ≤ a + 5 * xs.length ∧
      ∀ x ∈ xs, f x ≤ b ∨ b + 6 ≤ f x := by
  by_cases h : ∃ x ∈ xs, a < f x ∧ f x < a+6
  · obtain ⟨x,m,lt,gt⟩ := h
    obtain ⟨s,t,e⟩ := List.mem_iff_append.mp m
    subst xs
    obtain ⟨b,bb,ba,g⟩ := space f (a+5) (s++t)
    simp only [List.length_append,List.length_cons] at ba ⊢
    refine ⟨b, by omega, by omega, ?_⟩
    intro y my
    simp only [List.mem_append,List.mem_cons] at my
    rcases my with l|rfl|r
    · exact g y (by simp [l])
    · left; omega
    exact g y (by simp [r])
  refine ⟨a, by omega, by omega, ?_⟩
  intro x m
  have : ¬(a < f x ∧ f x < a+6) := fun e => h ⟨x,m,e⟩
  omega
termination_by xs.length
decreasing_by simp [e]


theorem splitDigit (q : l.length≤16) (h : ss l + ss r=0)
    (low : ∀ a∈l,(a.2:Int)≤k)
    (high : ∀ a∈r,k+6≤(a.2:Int)) : ss l=0 ∧ ss r=0 := by
  by_cases p : 0≤k
  · have d := Single.Digits.divides_ss (i:=k.toNat+6) (l:=r) (by
      intro a m;have := high a m;omega)
    have f := estimate (w:=l) (k:=k.toNat) (by intro a m;have := low a m;omega)
    rw [show ss r= -ss l by omega,Int.dvd_neg,dot,Int.pow_add,show (2:Int)^6=64 by decide] at d
    have a := Int.pow_pos (m:=k.toNat) (by decide : (0:Int)<2)
    have := Int.mul_le_mul_of_nonneg_right
      (show (l.length:Int)≤16 by omega) (Int.le_of_lt a)
    have v := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    omega
  cases l with
  | nil => simp [ss] at h ⊢;exact h
  | cons a l => have := low a List.mem_cons_self;omega

theorem filtered (q : w.length≤16) (h : ss w=0) (p : Dig → Bool)
    (low : ∀ a∈w,p a=true → (a.2:Int)≤k)
    (high : ∀ a∈w,p a=false → k+6≤(a.2:Int)) :
    ss (w.filter p)=0 ∧ ss (w.filter (fun a=> !p a))=0 := by
  rw [←Single.Digits.ss_perm (List.filter_append_perm p w),sum_append] at h
  exact splitDigit (Nat.le_trans (List.length_filter_le p w) q) h
    (fun a e => low a (List.mem_filter.mp e).1 (List.mem_filter.mp e).2)
    (fun a e => high a (List.mem_filter.mp e).1 (by simpa using (List.mem_filter.mp e).2))

theorem closeTo (q : w.length≤16) (h : ss w=0) (e : Nat) :
    ∃ p : Dig → Bool, (∀ d : Dig, d.2=e → p d=true) ∧
      (∀ d,p d=true → e≤d.2+5*w.length ∧ d.2≤e+5*w.length) ∧
      ss (w.filter p)=0 := by
  obtain ⟨hi,xh,hc,hg⟩ := space (fun d=>d.2) e w
  obtain ⟨lo,xl,lc,lg⟩ := space (fun d => -(d.2:Int)) (-(e:Int)) w
  let u (d : Dig) := decide ((d.2:Int) ≤ hi)
  let v (d : Dig) := decide ((d.2:Int) < -lo)
  have first := filtered (k:=hi) q h u
    (fun _ _ h => of_decide_eq_true h)
    (fun d m h => by have := hg d m; simp [u] at h; omega)
  have second := filtered (k:=-lo-6)
    (Nat.le_trans (List.length_filter_le u w) q) first.1 v
    (fun d m h => by have := lg d (List.mem_filter.mp m).1; simp [v] at h;omega)
    (fun d _ h => by simp [v] at h;omega)
  refine ⟨fun d=> !v d && u d,?_,?_,?_⟩
  · intro d m;simp [u,v];omega
  · intro d m;simp [u,v] at m;omega
  rw [←List.filter_filter]
  exact second.2
end Fixed.Tri
