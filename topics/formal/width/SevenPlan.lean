import SevenTree
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {M J H : Int} {m : Marks} {legal : Nat → Bool} {v : Map} {P : Int → Prop}
  {T basis : List Int} {forced : List Event} {prior used : Int → Int → Prop}
  {start : Nat} {req : List Req} {opts : List Pair} {y : Int} {q : Req}

def testFive (m : Marks) (legal : Nat → Bool) (xy : Pair) : FiveProof → Bool
  | .easy c => checkCommon m legal (bit xy.1 ||| bit xy.2) c
  | .all p q r s t =>
    let test := testTree m legal (bit xy.1 ||| bit xy.2)
    test [(bit m.a ||| bit m.B,m.C),(bit m.a ||| bit m.B,m.d)] p &&
    test [(bit m.C ||| bit m.a,m.B),(bit m.C,m.d)] q &&
    test [(bit m.d ||| bit m.a,m.B),(bit m.d,m.C)] r &&
    test [(bit m.C ||| bit m.B,m.a),(bit m.C,m.d)] s &&
    test [(bit m.d ||| bit m.B,m.a),(bit m.d,m.C)] t

theorem match_single (v : Map) (x y : Nat) : Match v (bit x,y) ([v x],v y) := by
  refine ⟨?_,rfl⟩
  intro P ini
  exact holds_bit.mpr (ini _ List.mem_cons_self)

theorem match_pair (v : Map) (x y z : Nat) :
    Match v (bit x ||| bit y,z) ([v x,v y],v z) :=
  ⟨Base.pair (p:=(x,y)) (.inl ⟨rfl,rfl⟩),rfl⟩

theorem match_root (v : Map) (x : Nat) : Match v (0,x) ([],v x) := ⟨Base.empty _ _,rfl⟩

theorem five_sound (tab : Table m v M J H legal) (st : ∀ x∈T,Small M x)
    (core : Core m v T) {x y : Int} (gate : Gate x y J)
    (five : Five (v m.a) (v m.B) (v m.C) (v m.d) forced)
    (hist : History J T [x,y] forced prior used)
    {xy : Pair} (pair : Same (v xy.1) (v xy.2) x y)
    {p : FiveProof} (yes : testFive m legal xy p) :
    Rebuild H T [x,y] forced prior used := by
  have base := Base.pair (p:=xy) pair
  cases p with
  | easy c =>
    exact common_sound tab st core base (.inr (.inr ⟨x,y,rfl,gate,five⟩)) hist (p:=c) yes
  | all p q r s t =>
    simp only [testFive,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨hp,hq⟩,hr⟩,hs⟩,ht⟩ := yes
    rcases five with l|l|l|l|l <;> subst forced
    · exact test_sound tab st core base hist
        (.cons (match_pair _ _ _ _) (.cons (match_pair _ _ _ _) .nil)) hp
    · exact test_sound tab st core base hist
        (.cons (match_pair _ _ _ _) (.cons (match_single _ _ _) .nil)) hq
    · exact test_sound tab st core base hist
        (.cons (match_pair _ _ _ _) (.cons (match_single _ _ _) .nil)) hr
    · exact test_sound tab st core base hist
        (.cons (match_pair _ _ _ _) (.cons (match_single _ _ _) .nil)) hs
    exact test_sound tab st core base hist
      (.cons (match_pair _ _ _ _) (.cons (match_single _ _ _) .nil)) ht

def testPlan (m : Marks) (legal : Nat → Bool) : Plan → Bool
  | .easy c => checkCommon m legal 0 c
  | .byLayout p q rest =>
    testTree m legal m.first [(0,m.d)] p &&
    testTree m legal m.second [(0,m.C)] q &&
    zipped (testFive m legal) m.rows rest

theorem plan_sound (tab : Table m v M J H legal)
    {p : Plan} (yes : testPlan m legal p) :
    Handles M J H (v m.a) (v m.B) (v m.C) (v m.d) := by
  intro T st _ ha hb hc hd basis forced prior used lay hist
  have core : Core m v T := holds_keys.mpr ⟨ha,hb,hc,hd⟩
  cases p with
  | easy c =>
    exact common_sound tab st core (Base.empty _ _) lay hist (p:=c) yes
  | byLayout p q rest =>
    simp only [testPlan,Bool.and_eq_true] at yes
    obtain ⟨⟨hp,hq⟩,f⟩ := yes
    rcases lay with ⟨e,l⟩|⟨e,l⟩|⟨x,y,e,gate,five⟩
    · subst basis;subst forced
      exact test_sound tab st core (Base.first _ _) hist (.cons (match_root _ _) .nil) hp
    · subst basis;subst forced
      exact test_sound tab st core (Base.second _ _) hist (.cons (match_root _ _) .nil) hq
    subst basis
    have sx := st _ (hist.start x (by simp))
    have sy := st _ (hist.start y (by simp))
    obtain ⟨xy,hxy,e⟩ := tab.cover x y sx sy gate
    obtain ⟨proof,ok⟩ := zipped_ok f xy hxy
    exact five_sound tab st core gate five hist e ok

#print axioms plan_sound
end Safe.Seven.Check
