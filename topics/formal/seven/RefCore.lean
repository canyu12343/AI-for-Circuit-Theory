import Cap

/- Diagnostic certificates for a *fixed* set of permitted labels.
   The model and first-exit lemma come from the submitted baseline. -/
namespace Acceptance.Ref
open Gap Safe
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

structure Step where
  z : Int
  a : Int
  b : Int
  q : Nat
  right : Bool
  plus : Bool

/-- For one equation, guard the only possible exponent when the equation holds. -/
def single (d n : Int) (ok : Nat → Bool) : Bool :=
  if d == 0 then false
  else if n % d == 0 then
    let j := (n / d).toNat.log2
    if j == 0 then true else if 2^j*d == n then ok j else true
  else true

theorem single_sound {d n : Int} {ok : Nat → Bool}
    (h : single d n ok = true) {q : Nat} (hp : 1 ≤ q)
    (he : 2^q*d = n) : ok q = true := by
  have hd : d ≠ 0 := by intro e; simp [single,e] at h
  have hm : n % d = 0 := by rw [← he]; simp
  have hj : (n / d).toNat.log2 = q := by
    rw [← he, Int.mul_ediv_cancel _ hd]
    change ((2 ^ q : Nat) : Int).toNat.log2 = q
    rw [Int.toNat_natCast,Nat.log2_two_pow]
  have hp' : q ≠ 0 := by omega
  simpa [single,hd,hm,hj,hp',he] using h

def three (d a b : Int) (ok : Nat → Nat → Bool) : Bool :=
  single d (a+b) (ok 0) && single d (a-b) (ok 1) && single d (b-a) (ok 2)

theorem three_sound {d a b : Int} {ok : Nat → Nat → Bool}
    (h : three d a b ok = true) {q : Nat} (hp : 1 ≤ q)
    (he : 2^q*d = a+b ∨ 2^q*d = a-b ∨ 2^q*d = b-a) :
    (2^q*d = a+b ∧ ok 0 q = true) ∨
    (2^q*d = a-b ∧ ok 1 q = true) ∨
    (2^q*d = b-a ∧ ok 2 q = true) := by
  simp only [three, Bool.and_eq_true] at h
  rcases he with v | v | v
  · exact Or.inl ⟨v,single_sound h.1.1 hp v⟩
  · exact Or.inr (Or.inl ⟨v,single_sound h.1.2 hp v⟩)
  · exact Or.inr (Or.inr ⟨v,single_sound h.2 hp v⟩)

/-- Branch 0 means a sum on the unscaled side. Branches 1, 2 use
    the two possible differences. An input shift plus uses branch 2. -/
def matchStep (e : Step) (right : Bool) (x a b : Int) (j q : Nat) : Bool :=
  x == e.z && right == e.right && q == e.q &&
    (if right then
      ((a == e.a && b == e.b) || (a == e.b && b == e.a)) &&
        ((j == 0) == e.plus)
     else a == e.a && b == e.b && j == (if e.plus then 2 else 0))

def testGate (e : Step) (a b x : Int) : Bool :=
  three a b x (matchStep e false x a b) &&
  three b a x (matchStep e false x b a) &&
  three x a b (matchStep e true x a b)

def Matches (e : Step) (r : Bool) (x a b : Int) (q : Nat) : Prop :=
  x = e.z ∧ r = e.right ∧ q = e.q ∧
  (if r then
     ((a = e.a ∧ b = e.b) ∨ (a = e.b ∧ b = e.a)) ∧
     (if e.plus then 2^q*x = a+b else 2^q*x = a-b ∨ 2^q*x = b-a)
   else a = e.a ∧ b = e.b ∧
     (if e.plus then 2^q*a = x-b else 2^q*a = b+x))

theorem match_left {e : Step} {x a b : Int} {q : Nat}
    (h : three a b x (matchStep e false x a b) = true)
    (hp : 1 ≤ q) (he : 2^q*a = b+x ∨ 2^q*a = b-x ∨ 2^q*a = x-b) :
    Matches e false x a b q := by
  have res := three_sound h hp he
  cases ep : e.plus <;>
    simp [matchStep,Matches,ep] at res ⊢ <;> grind

theorem match_right {e : Step} {x a b : Int} {q : Nat}
    (h : three x a b (matchStep e true x a b) = true)
    (hp : 1 ≤ q) (he : 2^q*x = a+b ∨ 2^q*x = a-b ∨ 2^q*x = b-a) :
    Matches e true x a b q := by
  have res := three_sound h hp he
  cases ep : e.plus <;>
    simp [matchStep,Matches,ep] at res ⊢ <;> grind

theorem gate_sound {e : Step} {x a b : Int} {s : Nat} {R : Nat → Prop}
    (h : testGate e a b x = true) (gate : CapGate s R a b x) :
    x = e.z ∧ (if e.right then R e.q else e.q ≤ s) := by
  simp only [testGate,Bool.and_eq_true] at h
  rcases gate with ⟨q,hq,hl,he⟩ | ⟨q,hq,hl,he⟩ | ⟨q,hq,hr,he⟩
  · have m := match_left h.1.1 hq he
    exact ⟨m.1, by rw [← m.2.1,← m.2.2.1]; exact hl⟩
  · have m := match_left h.1.2 hq he
    exact ⟨m.1, by rw [← m.2.1,← m.2.2.1]; exact hl⟩
  · have m := match_right h.2 hq he
    exact ⟨m.1, by rw [← m.2.1,← m.2.2.1]; exact hr⟩

def exits (S B : List Int) (e : Step) : Bool :=
  B.all fun x => S.all fun a => S.all fun b => testGate e a b x

def cut (V S B : List Int) (e : Step) : Bool :=
  decide (1 ∈ S) && decide (13 ∉ S) &&
  V.all (fun t => decide (t ∈ S) || decide (t ∈ B)) && exits S B e

theorem first_exit {V S B l : List Int} {s : Nat} {R : Nat → Prop} {e : Step}
    (h : cut V S B e = true) (c : Capped s R l) (sub : l ⊆ V) (target : (13:Int) ∈ l) :
    e.z ∈ l ∧ (if e.right then R e.q else e.q ≤ s) := by
  simp only [cut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true] at h
  have hn : (13:Int) ∉ S := h.1.1.2
  obtain ⟨x,hx,hout,a,ha,b,hb,hgate⟩ := c.outside h.1.1.1 (fun inc => hn (inc target))
  have hB := (h.1.2 x (sub hx)).resolve_left hout
  have hg := h.2
  simp only [exits,List.all_eq_true] at hg
  have eg := gate_sound (hg x hB a ha b hb) hgate
  exact ⟨eg.1 ▸ hx,eg.2⟩


/-- A concrete program is supplied in reverse topological order. -/
structure Instr where
  z : Int
  a : Int
  b : Int
  q : Nat
  right : Bool

def acceptsRow (s r : Nat) (g : Instr) (earlier : List Int) : Bool :=
  decide (g.a ∈ 1::earlier ∧ g.b ∈ 1::earlier ∧
    0 < g.z ∧ g.z % 2 = 1 ∧ 1 ≤ g.q ∧
    ((g.q ≤ s ∧ g.right = false ∧
      (2^g.q*g.a=g.b+g.z ∨ 2^g.q*g.a=g.b-g.z ∨ 2^g.q*g.a=g.z-g.b)) ∨
     (g.q ≤ r ∧ g.right = true ∧
      (2^g.q*g.z=g.a+g.b ∨ 2^g.q*g.z=g.a-g.b ∨ 2^g.q*g.z=g.b-g.a))))

def schedule (s r : Nat) : List Instr → Bool
  | [] => true
  | g::gs => acceptsRow s r g (gs.map Instr.z) && schedule s r gs

theorem schedule_sound {s r : Nat} {gs : List Instr} (cert : schedule s r gs = true) :
    Capped s (· ≤ r) (gs.map Instr.z) := by
  induction gs with
  | nil => exact .root
  | cons g gs ih =>
    simp only [schedule,Bool.and_eq_true,acceptsRow,decide_eq_true_eq] at cert
    rcases cert with ⟨⟨a,b,hp,ho,hq,h⟩,hgs⟩
    refine Capped.push (ih hgs) a b ?_ hp ⟨g.z/2, by omega⟩
    rcases h with left | right
    · exact Or.inl ⟨g.q,hq,left.1,left.2.2⟩
    · exact Or.inr (Or.inr ⟨g.q,hq,right.1,right.2.2⟩)

theorem any_circuit {l : List Int} (c : Gap.Circuit l) :
    ∃ s, Capped s (fun _ => True) l := by
  induction c with
  | root => exact ⟨0,.root⟩
  | push _ a b g p o ih =>
    obtain ⟨s,prev⟩ := ih
    rcases g with ⟨q,hq,eq⟩ | ⟨q,hq,eq⟩ | ⟨q,hq,eq⟩
    · exact ⟨max s q, .push (prev.mono (Nat.le_max_left s q) (fun _ t => t))
        a b (Or.inl ⟨q,hq,Nat.le_max_right s q,eq⟩) p o⟩
    · exact ⟨max s q, .push (prev.mono (Nat.le_max_left s q) (fun _ t => t))
        a b (Or.inr (Or.inl ⟨q,hq,Nat.le_max_right s q,eq⟩)) p o⟩
    · exact ⟨s,.push prev a b (Or.inr (Or.inr ⟨q,hq,trivial,eq⟩)) p o⟩

theorem two_more {T l : List Int} (nd : T.Nodup) (no1 : 1 ∉ T) (o : Gap.Outputs T l)
    {p q : Int} (dif : p ≠ q) (np : p ∉ T) (nq : q ∉ T) (hp : p ∈ l) (hq : q ∈ l) :
    T.length + 2 ≤ l.length := by
  have h1 := Gap.count_extra nd no1 o
  have h2 : [p,q] ⊆ Gap.Extra T l := by
    intro y hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact List.mem_filter.mpr ⟨hp,by simp [np]⟩
    · exact List.mem_filter.mpr ⟨hq,by simp [nq]⟩
  have h3 : [p,q].Nodup := by simp [dif]
  have h4 := h3.length_le_of_subset h2
  simp only [List.length_cons,List.length_nil] at h4
  omega

#print axioms two_more
#print axioms any_circuit
#print axioms schedule_sound

#print axioms match_left
#print axioms match_right
#print axioms first_exit
end Acceptance.Ref
