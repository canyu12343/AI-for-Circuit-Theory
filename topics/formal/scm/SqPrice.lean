import SqPackUpper
import SqGrid
import SkGridBits
namespace Single.Square

/-- At most two translates of a given positive two-point pattern occur. -/
def Twice (t : List Nat) :=
  ∀ d : Nat, 0<d → ∀ x ∈ t, x+d ∈ t → ∀ y ∈ t, y+d ∈ t →
    ∀ z ∈ t, z+d ∈ t → x=y ∨ x=z ∨ y=z

namespace Web
variable {W : Web} {F : Nat → List Nat} {t vs : List Nat} {k n : Nat}

theorem Realized.line (R : W.Realized t F) {x y d : Nat} (hd : 0<d)
    (a : x∈t) (b : x+d∈t) (c : y∈t) (e : y+d∈t) (ne : x≠y) :
    ∃ v, v<W.m ∧ [x,x+d,y,y+d].Nodup ∧ [x,x+d,y,y+d] ⊆ F v := by
  rcases R.equal x a (y+d) e (x+d) b y c (by omega) with h|h|⟨i,hi,nd,s⟩
  · omega
  · omega
  refine ⟨i,hi,?_,?_⟩
  · simp at nd ⊢
    omega
  intro j m
  apply s
  simp at m ⊢
  grind

theorem Realized.twice (R : W.Realized t F) : Twice t := by
  intro d hd x a b y c e z f g
  by_cases e1 : x=y
  · exact Or.inl e1
  by_cases e2 : x=z
  · exact Or.inr (Or.inl e2)
  by_cases e3 : y=z
  · exact Or.inr (Or.inr e3)
  obtain ⟨v,hv,nd,s⟩ := R.line hd a b c e e1
  obtain ⟨w,hw,nw,u⟩ := R.line hd a b f g e2
  obtain ⟨_,_,nl,_⟩ := R.line hd c e f g e3
  have eq : v=w := by
    by_cases same : v=w
    · exact same
    exact (Nat.ne_of_lt (Nat.lt_add_of_pos_right hd) (R.linear _ hv _ hw same
      x (s (by simp)) (u (by simp)) (x+d) (s (by simp)) (u (by simp)))).elim
  subst w
  have full := sub_of_full s nd (by rw [(R.four hv).1];rfl)
  have bad : z ∈ [x,x+d,y,y+d] := full (u (by simp))
  simp at nw nl bad
  omega

theorem Realized.binary_size (R : W.Realized t F) :
    0<ds t ∧ ds t % 2=1 ∧ ds t < dot (9*t.length^4+1) := by
  have nd : t.Nodup := R.spaced.imp (by intro x y h;omega)
  have odd := Digits.odd nd R.zero
  have := Digits.nonnegative t
  exact ⟨by omega,odd,Digits.bit_bound nd (fun _ h => Nat.lt_succ_of_le (R.small _ h))⟩

theorem Realized.price (R : W.Realized t F) (sz : t.length = 2^(k+1))
    (ind : W.Independent vs) (largest : ∀ u, W.Independent u → u.length ≤ vs.length) :
    ∃ n, t.length = 1 + n + vs.length ∧ Builds t (k+1) n ∧
      ∀ j, Solves t (k+1) j → n ≤ j := by
  obtain ⟨j,len,w⟩ := R.ceiling sz ind
  refine ⟨j,len,w,?_⟩
  intro n p
  obtain ⟨u,h,b⟩ := R.floor sz p
  have := largest _ h
  omega

/-- Formulating the budget additively avoids truncation for impossible thresholds. -/
theorem Realized.decision (R : W.Realized t F) (sz : t.length = 2^(k+1))
    (p : Nat) :
    (∃ vs, W.Independent vs ∧ p ≤ vs.length) ↔
      ∃ n, 1+n+p ≤ t.length ∧ Solves t (k+1) n := by
  constructor
  · rintro ⟨w,g,h⟩
    obtain ⟨j,e,a⟩ := R.ceiling sz g
    exact ⟨j,by omega,a.solves⟩
  · rintro ⟨j,h,w⟩
    obtain ⟨u,g,b⟩ := R.floor sz w
    exact ⟨u,g,by omega⟩

theorem Realized.decision_sync (R : W.Realized t F) (sz : t.length = 2^(k+1))
    (p : Nat) :
    (∃ vs, W.Independent vs ∧ p ≤ vs.length) ↔
      ∃ n, 1+n+p ≤ t.length ∧ Builds t (k+1) n := by
  constructor
  · rintro ⟨w,g,h⟩
    obtain ⟨j,e,a⟩ := R.ceiling sz g
    exact ⟨j,by omega,a⟩
  · rintro ⟨j,h,w⟩
    exact (R.decision sz p).mpr ⟨j,h,w.solves⟩

#print axioms Realized.twice
#print axioms Realized.binary_size
#print axioms Realized.price
#print axioms Realized.decision
#print axioms Realized.decision_sync
end Web
end Single.Square
