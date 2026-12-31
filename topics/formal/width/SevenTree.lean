import SevenStatus
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {M J H : Int} {m : Marks} {legal : Nat → Bool} {v : Map} {P : Int → Prop}
  {T basis : List Int} {forced : List Event} {prior used : Int → Int → Prop}
  {start : Nat} {req : List Req} {opts : List Pair} {y : Int} {q : Req}

def marked (req : List Req) (y : Nat) : Bool := req.any (fun q => q.2==y)

theorem marked_sure {y : Nat} (h : marked req y) (v : Map) : Sure v req (v y) := by
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp h
  exact ⟨q,hq,congrArg v (eq_of_beq e)⟩

def prepared (req : List Req) (src : Nat) := earlier req src ||| bit 1

def leaf (m : Marks) (legal : Nat → Bool) (start : Nat) (req : List Req) (opts : List Pair)
    (u v : Nat) (mand opt : List Nat) :=
  let ok := m.keys ||| bit u ||| bit v ||| endpoints req
  zipped (fun q script => seen (walk legal ok (prepared req q.1) script) q.2) req mand &&
  zipped (fun d script => marked req d.2 ||
      seen (walk legal (ok ||| bit d.2) (prepared req (start ||| bit d.1)) script) d.2)
    opts opt

theorem prepared_ok (root : v 1=1) (knownRoot : P 1)
    (hist : History J T basis forced prior used)
    (safe : ∀ q∈req, Must v T prior q)
    {S : Nat} (prem : Holds v (fun x => prior x y) S)
    (old : ∀ x, prior x y → P x) :
    Holds v P (prepared req S) :=
  holds_or.mpr ⟨(earlier_before hist.trans safe prem).weaken old,
    holds_bit.mpr (root.symm ▸ knownRoot)⟩

theorem leaf_sound (tab : Table m v M J H legal)
    (core : Core m v T) (hist : History J T basis forced prior used)
    (status : Status v start req opts T prior (Goal forced used))
    {u w : Nat} {mand opt : List Nat}
    (yes : leaf m legal start req opts u w mand opt) :
    Rebuild H T basis forced prior used := by
  refine ⟨v u,v w,tab.localBound _,tab.localBound _,?_⟩
  intro known root _ cl y goal old
  let ok := m.keys ||| bit u ||| bit w ||| endpoints req
  have good : Holds v (Allowed T (v u) (v w)) ok := by
    simp only [ok,holds_or,holds_bit]
    exact ⟨⟨⟨Holds.weaken core (fun _ h => .inl h),.inr (.inl rfl)⟩,.inr (.inr rfl)⟩,
      (ends_good status.mandatory).weaken (fun _ h => .inl h)⟩
  simp only [leaf,Bool.and_eq_true] at yes
  have mandatory : Sure v req y → known y := by
    rintro ⟨q,hq,eq⟩
    obtain ⟨script,hs⟩ := zipped_ok yes.1 q hq
    have prem := (status.mandatory q hq).2.2
    rw [eq] at prem
    have init := prepared_ok tab.root root hist status.mandatory prem old
    exact eq ▸ seen_walk tab.orcl cl good init hs
  rcases status.cover y goal with fixed | ⟨p,hp,eq,must⟩
  · exact mandatory fixed
  obtain ⟨script,hs⟩ := zipped_ok yes.2 p hp
  rw [Bool.or_eq_true] at hs
  rcases hs with h|h
  · exact mandatory (eq ▸ marked_sure h v)
  have prem := must.2.2
  change Holds v (fun x => prior x (v p.2)) (start ||| bit p.1) at prem
  rw [eq] at prem
  have init := prepared_ok tab.root root hist status.mandatory prem old
  have ok' : Holds v (Allowed T (v u) (v w)) (ok ||| bit p.2) :=
    holds_or.mpr ⟨good,holds_bit.mpr (.inl must.2.1)⟩
  exact eq ▸ seen_walk tab.orcl cl ok' init h

def checkTree (m : Marks) (legal : Nat → Bool) (start : Nat) :
    List Req → List Pair → Tree → Bool
  | req, _, .dead => req.any (fun q => seen q.1 q.2)
  | req, opts, .leaf u v mand opt => leaf m legal start req opts u v mand opt
  | req, opts, .split x y yes no =>
    let smaller := opts.erase (x,y)
    checkTree m legal start (promote start (x,y) :: req) smaller yes &&
      checkTree m legal start req smaller no

theorem tree_sound (tab : Table m v M J H legal)
    (core : Core m v T) (hist : History J T basis forced prior used)
    (status : Status v start req opts T prior (Goal forced used))
    {p : Tree} (yes : checkTree m legal start req opts p) :
    Rebuild H T basis forced prior used := by
  induction p generalizing req opts with
  | dead =>
    rw [checkTree] at yes
    obtain ⟨q,hq,e⟩ := List.any_eq_true.mp yes
    exact (hist.irrefl _ ((status.mandatory _ hq).2.2 _ e)).elim
  | leaf u w mand opt =>
    exact leaf_sound tab core hist status (u:=u) (w:=w) (mand:=mand) (opt:=opt) yes
  | split x y pos neg ih jh =>
    simp only [checkTree,Bool.and_eq_true] at yes
    by_cases active : Must v T prior (promote start (x,y))
    · exact ih (status.yes active) yes.1
    exact jh (status.no active) yes.2

def testTree (m : Marks) (legal : Nat → Bool) (start : Nat) (req : List Req) (p : Tree) :=
  checkTree m legal start (seed start req) (directions m.rows) p

theorem test_sound (tab : Table m v M J H legal) (st : ∀ x∈T,Small M x)
    (core : Core m v T) (base : Base v start basis)
    (hist : History J T basis forced prior used) (marks : Matches v req forced)
    {p : Tree} (yes : testTree m legal start req p) :
    Rebuild H T basis forced prior used :=
  tree_sound tab core hist (start_status tab st base hist marks) yes

#print axioms test_sound
end Safe.Seven.Check
