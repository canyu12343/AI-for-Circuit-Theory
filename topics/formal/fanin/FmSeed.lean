import FmDigits

/-!
Build the seed, including any positive translation dictionaries, from
the single unit. A label with a ladder of height V is built once and
then extended through V ordinary full gates. Independent seed items
can be built in parallel.
-/
namespace FanIn.Mixed
open FanIn.Tail

structure Entry where
  value : Nat
  digits : Nat
  ladder : Nat

def Entry.ok (g : Nat) (e : Entry) := 0<e.value ∧ e.value<g^e.digits
def Entry.cost (e : Entry) := 2*e.digits+e.ladder

def seedCost (book : List Entry) := (book.map Entry.cost).sum
def seedTime : List Entry → Nat
  | [] => 0
  | e::book => max e.cost (seedTime book)

/-- The unit itself is free. All other references point to paid entries. -/
def Stock (book : List Entry) (V x : Nat) : Prop :=
  V=0 ∧ x=1 ∨ ∃ e∈book, e.value=x ∧ V≤e.ladder

def Covers (g : Nat) (net : Graph) (time : Nat) (book : List Entry) : Prop :=
  ∀ V x, Stock book V x → Powers g net time V x

variable {g r x : Nat} {net : Graph} {book : List Entry}

theorem numeral (hg : 2≤g) (c : Circuit g net) (pos : 0<x) (lt : x<g^r) :
    ∃ out n, n≤2*r ∧ Extends g net out n ∧ Ready out (2*r) x := by
  induction r generalizing x with
  | zero => simp at lt; omega
  | succ r ih =>
    by_cases tiny : x<g
    · have unit : Ready net 0 1 := Or.inl rfl
      obtain ⟨out,n,how,e,y⟩ := small_add (y:=x-1) c unit (by omega)
      rw [Nat.add_sub_of_le pos] at y
      exact ⟨out,n,by omega,e,y.later (by omega)⟩
    have gp : 0<g := by omega
    have xp : 1≤x/g := (Nat.le_div_iff_mul_le gp).2 (by omega)
    have upper : x/g<g^r := (Nat.div_lt_iff_lt_mul gp).2 (by rwa [←Nat.pow_succ])
    obtain ⟨mid,m,mb,e,p⟩ := ih xp upper
    obtain ⟨post,f,pow⟩ := full_steps hg e.legal p 1
    have carried := pow _ (Nat.le_refl _)
    rw [Nat.pow_one] at carried
    obtain ⟨out,n,nb,t,last⟩ := small_add f.legal carried (Nat.mod_lt x gp)
    rw [Nat.div_add_mod,show 2*r+1+1=2*(r+1) by omega] at last
    exact ⟨out,m+1+n,by omega,(e.thenDo f).thenDo t,last⟩

theorem seed (hg : 2≤g) (ok : ∀ e∈book, e.ok g) :
    ∃ net, Circuit g net ∧ net.length≤seedCost book ∧ Covers g net (seedTime book) book := by
  induction book with
  | nil =>
    refine ⟨[],by simp [Circuit],Nat.zero_le _,?_⟩
    intro V x h v hv
    simp only [Stock,List.not_mem_nil,false_and,exists_false,or_false] at h
    exact Or.inl (by simp [h.2,show v=0 by omega])
  | cons a book ih =>
    obtain ⟨mid,c,m,known⟩ := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    obtain ⟨positive,upper⟩ := ok a (List.mem_cons_self ..)
    obtain ⟨post,n,cap,e,y⟩ := numeral hg c positive upper
    obtain ⟨out,f,all⟩ := full_steps hg e.legal y a.ladder
    refine ⟨out,f.legal,?_,?_⟩
    · rw [f.cost,e.cost]
      simp only [seedCost,Entry.cost,List.map_cons,List.sum_cons] at m ⊢
      omega
    intro V z h
    have old : Stock book V z → Powers g out (seedTime (a::book)) V z :=
      fun s => ((known _ _ s).keep (e.thenDo f)).later (by rw [seedTime]; omega)
    rcases h with unit|⟨b,hb,bz,bl⟩
    · exact old (Or.inl unit)
    rcases List.mem_cons.mp hb with eq|rest
    · subst b z
      intro v hv
      exact (all _ (by omega)).later (by rw [seedTime,Entry.cost]; omega)
    · exact old (.inr ⟨b,rest,bz,bl⟩)

end FanIn.Mixed
