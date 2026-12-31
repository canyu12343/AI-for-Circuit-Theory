import SevenMask
namespace Safe.Seven.Check
open Gap Safe.Dual

abbrev Pair := Nat × Nat
abbrev Req := Nat × Nat  -- mask of predecessors, identifier of output

structure Marks where
  a : Nat
  B : Nat
  C : Nat
  d : Nat
  rows : List Pair
  deriving Repr

def directions (rows : List Pair) := rows.flatMap (fun p => [p,p.swap])

def Marks.keys (m : Marks) := bit m.a ||| bit m.B ||| bit m.C ||| bit m.d
def Marks.first (m : Marks) := bit m.a ||| bit m.B ||| bit m.C
def Marks.second (m : Marks) := bit m.a ||| bit m.B ||| bit m.d

structure Table (m : Marks) (v : Map) (M J H : Int) (legal : Nat → Bool) : Prop where
  root : v 1=1
  localBound : ∀ x, Small H (v x)
  cover : ∀ x y, Small M x → Small M y → Gate x y J →
    ∃ p∈m.rows, Same (v p.1) (v p.2) x y
  orcl : Oracle v legal

structure Common where
  u : Nat
  v : Nat
  code : Nat
  paths : List Nat
  deriving Repr

inductive Tree where
  | dead
  | leaf (u v : Nat) (mand opt : List Nat)
  | split (x y : Nat) (yes no : Tree)
  deriving Repr

inductive FiveProof where
  | easy (plan : Common)
  | all (p q r s t : Tree)
  deriving Repr

inductive Plan where
  | easy (plan : Common)
  | byLayout (first second : Tree) (rest : List FiveProof)
  deriving Repr

def zipped {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => test a b && zipped test as bs

theorem zipped_ok {α β : Type} {test : α → β → Bool} {as : List α} {bs : List β}
    (yes : zipped test as bs) : ∀ a∈as, ∃ b, test a b := by
  induction as generalizing bs with
  | nil => simp
  | cons a rest ih =>
    cases bs with
    | nil => simp [zipped] at yes
    | cons b bs =>
      simp only [zipped,Bool.and_eq_true] at yes
      intro x hx
      rcases List.mem_cons.mp hx with h|h
      · exact ⟨b,h.symm ▸ yes.1⟩
      exact ih yes.2 x h

variable {M J H : Int} {m : Marks} {legal : Nat → Bool} {v : Map} {P : Int → Prop}
  {T basis : List Int} {forced : List Event} {prior used : Int → Int → Prop}
  {start : Nat}

theorem Table.direction (tab : Table m v M J H legal) {x y : Int}
    (sx : Small M x) (sy : Small M y) (g : Gate x y J) :
    ∃ d∈directions m.rows, v d.1=x ∧ v d.2=y := by
  obtain ⟨p,hp,e|e⟩ := tab.cover x y sx sy g
  · exact ⟨p,List.mem_flatMap.mpr ⟨p,hp,by simp⟩,e⟩
  exact ⟨p.swap,List.mem_flatMap.mpr ⟨p,hp,by simp⟩,e.2,e.1⟩

@[simp] theorem holds_keys : Holds v P m.keys ↔
    P (v m.a) ∧ P (v m.B) ∧ P (v m.C) ∧ P (v m.d) := by
  simp [Marks.keys,and_assoc]

def Core (m : Marks) (v : Map) (T : List Int) := Holds v (fun x => x∈T) m.keys

def Base (v : Map) (start : Nat) (basis : List Int) :=
  ∀ P : Int → Prop, (∀ x∈basis, P x) → Holds v P start

theorem Base.pair {p : Pair} {x y : Int} (eq : Same (v p.1) (v p.2) x y) :
    Base v (bit p.1 ||| bit p.2) [x,y] := by
  intro P ini
  have hx := ini x (by simp)
  have hy := ini y (by simp)
  simp only [holds_or,holds_bit]
  rcases eq with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> exact ⟨by assumption,by assumption⟩

theorem Base.first (m : Marks) (v : Map) : Base v m.first [v m.a,v m.B,v m.C] := by
  intro P ini
  simp only [Marks.first,holds_or,holds_bit]
  exact ⟨⟨ini _ (by simp),ini _ (by simp)⟩,ini _ (by simp)⟩

theorem Base.second (m : Marks) (v : Map) : Base v m.second [v m.a,v m.B,v m.d] := by
  intro P ini
  simp only [Marks.second,holds_or,holds_bit]
  exact ⟨⟨ini _ (by simp),ini _ (by simp)⟩,ini _ (by simp)⟩

theorem Base.empty (v : Map) (basis : List Int) : Base v 0 basis := by
  intro _ _
  exact holds_zero

def allSet (S : Nat) (m : Marks) :=
  seen S m.a && seen S m.B && seen S m.C && seen S m.d

def checkCommon (m : Marks) (legal : Nat → Bool) (start : Nat) (p : Common) :=
  let ok := m.keys ||| bit p.u ||| bit p.v
  let S := walk legal ok (start ||| bit 1) p.code
  allSet S m && zipped (fun d script =>
    seen (walk legal (ok ||| bit d.2) (S ||| bit d.1) script) d.2)
    (directions m.rows) p.paths

theorem common_sound (tab : Table m v M J H legal) (st : ∀ x∈T,Small M x)
    (core : Core m v T) (base : Base v start basis)
    (layout : Layout J (v m.a) (v m.B) (v m.C) (v m.d) basis forced)
    (hist : History J T basis forced prior used)
    {p : Common} (yes : checkCommon m legal start p) :
    Rebuild H T basis forced prior used := by
  refine ⟨v p.u,v p.v,tab.localBound _,tab.localBound _,?_⟩
  intro known root ini cl y goal old
  let ok := m.keys ||| bit p.u ||| bit p.v
  let S := walk legal ok (start ||| bit 1) p.code
  have init : Holds v known (start ||| bit 1) :=
    holds_or.mpr ⟨base _ ini,holds_bit.mpr (tab.root.symm ▸ root)⟩
  have allow : Holds v (Allowed T (v p.u) (v p.v)) ok := by
    simp only [ok,holds_or,holds_bit]
    exact ⟨⟨Holds.weaken core (fun _ h => .inl h),.inr (.inl rfl)⟩,.inr (.inr rfl)⟩
  have reach : Holds v known S := walk_safe tab.orcl cl allow init _
  unfold checkCommon at yes
  dsimp only at yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨main,opts⟩ := yes
  rcases goal with fixed|⟨x,extra⟩
  · have t := Forced_k layout fixed
    change allSet S m at main
    simp only [allSet,Bool.and_eq_true] at main
    obtain ⟨⟨⟨ka,kb⟩,kc⟩,kd⟩ := main
    simp at t
    rcases t with e|e|e|e <;> subst y
    · exact reach _ ka
    · exact reach _ kb
    · exact reach _ kc
    exact reach _ kd
  obtain ⟨mx,my,pre,gate,_⟩ := hist.extra _ _ extra
  obtain ⟨d,hd,ex,ey⟩ := tab.direction (st _ mx) (st _ my) gate
  obtain ⟨script,hs⟩ := zipped_ok opts d hd
  have init' : Holds v known (S ||| bit d.1) :=
    holds_or.mpr ⟨reach,holds_bit.mpr (ex.symm ▸ old x pre)⟩
  have allow' : Holds v (Allowed T (v p.u) (v p.v)) (ok ||| bit d.2) :=
    holds_or.mpr ⟨allow,holds_bit.mpr (.inl (ey.symm ▸ my))⟩
  exact ey ▸ seen_walk tab.orcl cl allow' init' hs

#print axioms common_sound
end Safe.Seven.Check
