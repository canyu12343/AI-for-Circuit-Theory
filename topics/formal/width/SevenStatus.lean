import SevenPlanData
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {M J H : Int} {m : Marks} {legal : Nat → Bool} {v : Map} {P : Int → Prop}
  {T basis : List Int} {forced : List Event} {prior used : Int → Int → Prop}
  {start : Nat} {req : List Req} {opts : List Pair} {y : Int} {q : Req}

def Must (v : Map) (T : List Int) (prior : Int → Int → Prop) (q : Req) :=
  Holds v (fun x => x∈T) q.1 ∧ v q.2∈T ∧ Holds v (fun x => prior x (v q.2)) q.1

def promote (start : Nat) (p : Pair) : Req := (start ||| bit p.1,p.2)

def Sure (v : Map) (req : List Req) (y : Int) := ∃ q∈req, v q.2=y

structure Status (v : Map) (start : Nat) (req : List Req) (opts : List Pair)
    (T : List Int) (prior : Int → Int → Prop) (goal : Int → Prop) : Prop where
  strict : ∀ x, ¬prior x x
  trans : ∀ x y z, prior x y → prior y z → prior x z
  mandatory : ∀ q∈req, Must v T prior q
  cover : ∀ y, goal y → Sure v req y ∨
    ∃ p∈opts, v p.2=y ∧ Must v T prior (promote start p)

variable {goal : Int → Prop} {p : Pair}
theorem Status.yes (k : Status v start req opts T prior goal)
    (yes : Must v T prior (promote start p)) :
    Status v start (promote start p :: req) (opts.erase p) T prior goal := by
  refine ⟨k.strict,k.trans,?_,?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with e|e
    · exact e.symm ▸ yes
    exact k.mandatory _ e
  intro y gy
  rcases k.cover y gy with ⟨q,hq,e⟩|⟨d,hd,e,g⟩
  · exact .inl ⟨q,List.mem_cons_of_mem _ hq,e⟩
  by_cases dm : d=p
  · subst d
    exact .inl ⟨_,List.mem_cons_self,e⟩
  exact .inr ⟨d,(List.mem_erase_of_ne dm).mpr hd,e,g⟩

theorem Status.no (k : Status v start req opts T prior goal)
    (no : ¬Must v T prior (promote start p)) :
    Status v start req (opts.erase p) T prior goal := by
  refine ⟨k.strict,k.trans,k.mandatory,?_⟩
  intro y gy
  rcases k.cover y gy with h|⟨d,hd,e,g⟩
  · exact .inl h
  have dm : d≠p := fun eq => no (eq ▸ g)
  exact .inr ⟨d,(List.mem_erase_of_ne dm).mpr hd,e,g⟩

def earlier (req : List Req) (S : Nat) : Nat :=
  req.foldl (fun s q => if seen s q.2 then s ||| q.1 else s) S

theorem earlier_before (trans : ∀ x y z, prior x y → prior y z → prior x z)
    (safe : ∀ q∈req, Must v T prior q)
    {S : Nat} (old : Holds v (fun x => prior x y) S) :
    Holds v (fun x => prior x y) (earlier req S) := by
  induction req generalizing S with
  | nil => exact old
  | cons q qs ih =>
    rw [earlier,List.foldl_cons]
    apply ih (fun r hr => safe r (List.mem_cons_of_mem _ hr))
    split
    next h =>
      rw [holds_or]
      exact ⟨old,(safe q List.mem_cons_self).2.2.weaken
        (fun _ t => trans _ _ _ t (old q.2 h))⟩
    exact old

def endpoints (req : List Req) : Nat :=
  req.foldr (fun q v => q.1 ||| bit q.2 ||| v) 0

theorem ends_good (safe : ∀ q∈req, Must v T prior q) :
    Holds v (fun x => x∈T) (endpoints req) := by
  induction req with
  | nil => exact holds_zero
  | cons q qs ih =>
    obtain ⟨a,b,_⟩ := safe q List.mem_cons_self
    exact holds_or.mpr ⟨holds_or.mpr ⟨a,holds_bit.mpr b⟩,
      ih (fun r hr => safe r (List.mem_cons_of_mem _ hr))⟩

def Match (v : Map) (q : Req) (e : Event) := Base v q.1 e.1 ∧ v q.2=e.2

inductive Matches (v : Map) : List Req → List Event → Prop where
  | nil : Matches v [] []
  | cons {q : Req} {e : Event} {qs : List Req} {fs : List Event} :
    Match v q e → Matches v qs fs → Matches v (q::qs) (e::fs)

def seed (start : Nat) (qs : List Req) :=
  qs.map (fun q => (start ||| q.1,q.2))

theorem Matches.forward (h : Matches v req forced) :
    ∀ q∈req, ∃ e∈forced, Match v q e := by
  induction h with
  | nil => simp
  | @cons q e _ _ m _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with l|r
    · exact ⟨e,List.mem_cons_self,l.symm ▸ m⟩
    obtain ⟨f,hf,mm⟩ := ih t r
    exact ⟨f,List.mem_cons_of_mem _ hf,mm⟩

theorem Matches.backward (h : Matches v req forced) :
    ∀ e∈forced, ∃ q∈req, Match v q e := by
  induction h with
  | nil => simp
  | @cons q e _ _ m _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with l|r
    · exact ⟨q,List.mem_cons_self,l.symm ▸ m⟩
    obtain ⟨a,ha,mm⟩ := ih t r
    exact ⟨a,List.mem_cons_of_mem _ ha,mm⟩

theorem start_status (tab : Table m v M J H legal)
    (st : ∀ x∈T,Small M x) (base : Base v start basis)
    (hist : History J T basis forced prior used) (marks : Matches v req forced) :
    Status v start (seed start req) (directions m.rows) T prior (Goal forced used) := by
  refine ⟨hist.irrefl,hist.trans,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hq
    obtain ⟨e,he,matchE,eo⟩ := marks.forward _ hr
    obtain ⟨out,src⟩ := hist.fixed _ he
    have target : Goal forced used e.2 := .inl (List.mem_map_of_mem he)
    subst q
    simp only [Must,eo,holds_or]
    exact ⟨⟨base _ hist.start,matchE _ (fun x hx => (src x hx).1)⟩,out,
      base _ (fun x hx => hist.start_prior x hx _ target),matchE _ (fun x hx => (src x hx).2)⟩
  intro y gy
  rcases gy with hy|⟨x,extra⟩
  · obtain ⟨e,he,eo⟩ := List.mem_map.mp hy
    obtain ⟨q,hq,_,eq⟩ := marks.backward e he
    exact .inl ⟨_,List.mem_map_of_mem hq,eq.trans eo⟩
  obtain ⟨mx,my,pre,g,_⟩ := hist.extra x y extra
  obtain ⟨d,hd,vx,vy⟩ := tab.direction (st _ mx) (st _ my) g
  refine .inr ⟨d,hd,vy,?_⟩
  have target : Goal forced used y := .inr ⟨x,extra⟩
  simp only [Must,promote,holds_or,holds_bit,vx,vy]
  exact ⟨⟨base _ hist.start,mx⟩,my,base _ (fun z hz => hist.start_prior z hz _ target),pre⟩

#print axioms start_status
end Safe.Seven.Check
