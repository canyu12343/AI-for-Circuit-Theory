import FtProject
import FaTest

namespace Fixed.Ratios
open Four

/-- In a test each pair is multiplied by its own arbitrary signed power.
    This leaves its ratio exponent unchanged. The two additional D terms
    respectively come from the D parent and the output known to have D type.
    Here k clears the finitely many powers of two in denominators. -/
def Pair.test (B : Book) (d : List Int) (A G H : Pair) :=
  ∃ (P Q R : Slot) (p q : Term) (k : Int), P.axis = A ∧ Q.axis = G ∧ R.axis = H ∧
    Proper k (coeffs (Slot.three P Q R)) ∧ 0 ≤ p.exp + k ∧ 0 ≤ q.exp + k ∧
    score k (twoWords d p q (B.expand (Slot.three P Q R))) = 0

variable {B : Book} {S : Addresses} {d : List Int}
theorem Pair.test.sound {A G H : Pair}
    (test : A.test B d G H) (ok : B.WithD S d)
    (cover : ∀ i, A.present i ∨ G.present i ∨ H.present i) :
    A.link G H := by
  obtain ⟨P,Q,R,p,q,k,rfl,rfl,rfl,pr,p1,p2,zero⟩ := test
  have hit : ∀ (U : Slot) (i : Axis), U.axis.present i → ∃ t ∈ U.tokens, t.1 = i := by
    intro U i hi
    rcases hi with h|h
    · exact ⟨U.fst, by simp [Slot.tokens], h.symm⟩
    · exact ⟨U.snd, by simp [Slot.tokens], h.symm⟩
  have rain : Rainbow (Slot.three P Q R) := by
    intro i
    simp only [Slot.three,List.mem_append]
    rcases cover i with h|h|h
    · obtain ⟨t,u,v⟩ := hit _ _ h
      exact ⟨t,.inl (.inl u),v⟩
    · obtain ⟨t,u,v⟩ := hit _ _ h
      exact ⟨t,.inl (.inr u),v⟩
    · obtain ⟨t,u,v⟩ := hit _ _ h
      exact ⟨t,.inr u,v⟩
  exact Slot.projected pr (B.sixD ok rfl rain pr p1 p2 zero).2.2

/-- Unprojected tests. Only the relative exponents on the two letters
    of each slot are shared between different uses. -/
structure Chain (B : Book) (d : List Int) (m : Nat) where
  a : Axis
  b : Axis
  c : Axis
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  u : Pair
  v : Pair
  w : Pair
  inventory : u.exp.natAbs + v.exp.natAbs + w.exp.natAbs = 1
  x : Nat → Pair
  y : Nat → Int
  z : Nat → Int
  init : x 0 = u
  step : ∀ i < m, (x (i+1)).edge a (if i%2=0 then c else b)
  distinct : ∀ i, u.present i ∨ w.present i
  first : ∀ i < m, (x i).test B d ⟨a,(if i%2=0 then c else b),y i⟩ w
  second : ∀ i < m, (Pair.mk a (if i%2=0 then c else b) (y i)).test B d
    ⟨(if i%2=0 then b else c),(if i%2=0 then c else b),z i⟩ (if i%2=0 then u else v)
  third : ∀ i < m, (x i).test B d ⟨(if i%2=0 then b else c),(if i%2=0 then c else b),z i⟩ (x (i+1))

namespace Chain
variable {m : Nat} (L : Chain B d m)

theorem axes (i : Axis) : i = L.a ∨ i = L.b ∨ i = L.c := by
  exact (show ∀ a b c i : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    i = a ∨ i = b ∨ i = c by decide) L.a L.b L.c i L.ab L.ac L.bc

theorem side {i j : Axis} {P : Pair} (h : P.edge i j) : P.present i ∧ P.present j := by
  unfold Pair.edge at h
  unfold Pair.present
  grind

theorem firstProjected (ok : B.WithD S d) (i : Nat) (h : i < m) :
    (L.x i).link ⟨L.a,(if i%2=0 then L.c else L.b),L.y i⟩ L.w := by
  apply (L.first i h).sound ok
  intro j
  cases i with
  | zero =>
    rw [L.init]
    rcases L.distinct j with u|w
    · exact .inl u
    · exact .inr (.inr w)
  | succ i =>
    have hx := side (L.step i (by omega))
    have ax := L.axes j
    by_cases h0 : i%2=0
    · have h1 : (i+1)%2 ≠ 0 := by omega
      simp only [h0,h1,ite_true,ite_false,Pair.present] at hx ⊢
      grind
    · have h1 : (i+1)%2 = 0 := by omega
      simp only [h0,h1,ite_true,ite_false,Pair.present] at hx ⊢
      grind

def project (ok : B.WithD S d) : Layout m where
  a := L.a
  b := L.b
  c := L.c
  ab := L.ab
  ac := L.ac
  bc := L.bc
  u := L.u
  v := L.v
  w := L.w
  inventory := L.inventory
  x := L.x
  y := L.y
  z := L.z
  init := L.init
  step := L.step
  first := L.firstProjected ok
  second := by
    intro i hi
    apply (L.second i hi).sound ok
    intro j
    have := L.axes j
    unfold Pair.present
    split <;> grind
  third := by
    intro i hi
    apply (L.third i hi).sound ok
    intro j
    have ax := L.axes j
    have h := (side (L.step i hi)).1
    unfold Pair.present at h ⊢
    split <;> grind

theorem shift_gap (ok : B.WithD S d) (hm : 2 ≤ m) :
    2^m ≤ 3*(L.x m).exp.natAbs+4 := (L.project ok).exponential hm

theorem word {v : Int} {w cap : Nat} (ok : B.WithD S d) (hm : 2 ≤ m)
    (val : Encodes v (L.x m).exp cap) (bound : v.natAbs < 2^w) :
    2^m ≤ 3*(max w cap+cap)+4 := (L.project ok).word hm val bound

end Chain
end Fixed.Ratios
