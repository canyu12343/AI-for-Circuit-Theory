import SevenWide
namespace Safe.Seven.Check
open Gap Safe.Dual

abbrev Map := Nat → Int
def bit (i : Nat) := 1 <<< i
def seen (s i : Nat) := s.testBit i
def Holds (v : Map) (P : Int → Prop) (s : Nat) := ∀ i, seen s i → P (v i)

variable {v : Map} {P Q : Int → Prop} {x y i j s t : Nat} {T : List Int} {u u' : Int}

@[simp] theorem seen_bit : seen (bit i) j ↔ j=i := by
  unfold seen bit
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,r⟩
    by_cases e : j=i
    · exact e
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (show 0<j-i by omega)
    rw [hk,Nat.zero_add,Nat.testBit_succ] at r
    simp at r
  · intro e
    subst j
    exact ⟨by omega,by rw [Nat.sub_self];decide⟩

@[simp] theorem seen_or : seen (s ||| t) i ↔ seen s i ∨ seen t i := by
  simp [seen,Nat.testBit_or]

@[simp] theorem holds_bit : Holds v P (bit i) ↔ P (v i) := by
  unfold Holds;simp

@[simp] theorem holds_or : Holds v P (s ||| t) ↔ Holds v P s ∧ Holds v P t := by
  unfold Holds
  constructor
  · intro h
    exact ⟨fun i hi => h i (seen_or.mpr (.inl hi)),fun i hi => h i (seen_or.mpr (.inr hi))⟩
  rintro ⟨l,r⟩ i hi
  exact (seen_or.mp hi).elim (l i) (r i)

@[simp] theorem holds_zero : Holds v P 0 := by simp [Holds,seen]

theorem Holds.weaken (h : Holds v P s) (f : ∀ x,P x → Q x) : Holds v Q s :=
  fun i hi => f _ (h i hi)

abbrev Allowed (T : List Int) (u v x : Int) := x∈T ∨ x=u ∨ x=v

def arg1 (token : Nat) := token &&& 127
def arg2 (token : Nat) := (token >>> 7) &&& 127
def out (token : Nat) := (token >>> 14) &&& 127

def Oracle (v : Map) (legal : Nat → Bool) :=
  ∀ x, legal x → Gate (v (arg1 x)) (v (arg2 x)) (v (out x))

def fire (legal : Nat → Bool) (ok init token : Nat) : Nat :=
  if seen init (arg1 token) && seen init (arg2 token) &&
      seen ok (out token) && legal token then init ||| bit (out token)
  else init

def execute (legal : Nat → Bool) (ok : Nat) : Nat → Nat → Nat → Nat
  | 0, init, _ => init
  | n+1, init, trail =>
    if trail==0 then init
    else execute legal ok n (fire legal ok init (trail &&& 4294967295)) (trail >>> 32)

def walk (legal : Nat → Bool) (ok init trail : Nat) := execute legal ok 16 init trail

variable {legal : Nat → Bool} {ok init : Nat}

theorem fire_safe (orcl : Oracle v legal) (cl : Closed T u u' P)
    (avail : Holds v (Allowed T u u') ok) (old : Holds v P init) (token : Nat) :
    Holds v P (fire legal ok init token) := by
  unfold fire
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨x,y⟩,z⟩,e⟩ := h
    exact holds_or.mpr ⟨old,holds_bit.mpr (cl _ _ _ (old _ x) (old _ y) (avail _ z) (orcl _ e))⟩
  exact old

theorem execute_safe (orcl : Oracle v legal) (cl : Closed T u u' P)
    (avail : Holds v (Allowed T u u') ok) (old : Holds v P init) (trail n : Nat) :
    Holds v P (execute legal ok n init trail) := by
  induction n generalizing init trail with
  | zero => exact old
  | succ n ih =>
    rw [execute]
    split
    · exact old
    exact ih (fire_safe orcl cl avail old _) _

theorem walk_safe (orcl : Oracle v legal) (cl : Closed T u u' P)
    (avail : Holds v (Allowed T u u') ok) (old : Holds v P init) (trail : Nat) :
    Holds v P (walk legal ok init trail) := execute_safe orcl cl avail old _ _

theorem seen_walk (orcl : Oracle v legal) (cl : Closed T u u' P)
    (avail : Holds v (Allowed T u u') ok) (old : Holds v P init) {trail : Nat}
    (yes : seen (walk legal ok init trail) y) : P (v y) :=
  walk_safe orcl cl avail old _ _ yes

#print axioms seen_walk
end Safe.Seven.Check
