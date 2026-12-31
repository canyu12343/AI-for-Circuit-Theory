import MCPrivate

/- A prefix stores a packet for each value available in the old graph.
On reassignment it may denote a different fundamental or zero. Previously
computed targets remain present exactly, as required by later anchors. -/
namespace Safe.Dyad
open Gap Safe.Block

def shiftSize (w k : Nat) := boxBound k (w+k)
def width (w k : Nat) := w+k+k*shiftSize w k
def Limited (h B : Nat) (y : Vec) := ∀ i<h, (y i).natAbs≤B
abbrev Book := Int → Packet

def Record (w h : Nat) (x : Vec) (A : Book) (l : List Int) :=
  ∀ a∈1::l, Valid w h (A a) ∧ ∃ p : Nat, val h x (A a)=2^p*a

structure Outcome (W h : Nat) (T l : List Int) (A : Book) (y : Vec) (m : List Int) : Prop where
  graph : Circuit m
  fit : Fits W m
  length : m.length≤l.length
  done : ∀ a∈T, a∈1::l → a∈1::m
  haveAll : ∀ a∈1::l, Have m (val h y (A a))

def Model (w k h : Nat) (T l : List Int) :=
  ∃ x A, Record w h x A l ∧
    ∀ y, Preserve (List.range h) (w+k) x y → Limited h (shiftSize w k) y →
      ∃ m, Outcome (width w k) h T l A y m

def put (A : Book) (u : Int) (P : Packet) : Book := fun v => if v=u then P else A v

variable {w h k : Nat} {a b c : Int} {l m T : List Int} {x y : Vec} {A : Book}
    {L : Packet}

theorem w_le (w k : Nat) : w≤width w k := by unfold width;omega

theorem packet_limit (le : h≤k) (ok : Valid w h L) (bd : Limited h (shiftSize w k) y) :
    -(2:Int)^(width w k)<val h y L ∧ val h y L<2^(width w k) := by
  have := val_bound ok bd
  have hh := Nat.mul_le_mul_right (shiftSize w k) le
  have cap := pow_le (show w+h+h*shiftSize w k≤width w k by unfold width;omega)
  omega

theorem item {c a : Int} (ha : a∈1::c::l) (ne : a≠c) : a∈1::l := by
  rcases List.mem_cons.mp ha with e|rest
  · exact List.mem_cons.mpr (.inl e)
  exact List.mem_cons.mpr (.inr ((List.mem_cons.mp rest).resolve_left ne))

theorem extend_one (sub : l⊆m) : (1:Int)::l⊆1::m := by
  intro a ha
  rcases List.mem_cons.mp ha with e|old
  · exact List.mem_cons.mpr (.inl e)
  exact List.mem_cons.mpr (.inr (sub old))

theorem put_here (A : Book) (c : Int) (L : Packet) : put A c L c=L := by simp [put]
theorem put_other (A : Book) (L : Packet) (ne : a≠c) : put A c L a=A a := by simp [put,ne]

theorem start (hw : 1≤w) (k : Nat) (T : List Int) : Model w k 0 T [] := by
  have one : (1:Int)<2^w := by have := pow_le hw;omega
  refine ⟨fun _ => 0,anchor,?_,?_⟩
  · intro a ha
    have e : a=1 := List.mem_singleton.mp ha
    rw [e]
    exact ⟨anchor_valid (by decide) one 0,_,anchor_val _ _ _⟩
  intro y _ _
  exact ⟨[],.root,by simp [Fits],Nat.le_refl _,fun _ _ ha => ha,
    fun _ ha => anchor_have ha y 0⟩

theorem record_step (rec₀ : Record w h x A l) (ha : a∈1::l) (hb : b∈1::l)
    (g : Gate a b c) :
    Valid w h (A a) ∧ Valid w h (A b) ∧
      ∃ s t p q r, Eqn (val h x (A a)) (val h x (A b)) c s t p q r := by
  obtain ⟨va,i,ea⟩ := rec₀ a ha
  obtain ⟨vb,j,eb⟩ := rec₀ b hb
  exact ⟨va,vb,eqn_lift g ea eb⟩

theorem goal_step (src : Model w k h T l) (le : h≤k) (ha : a∈1::l) (hb : b∈1::l)
    (g : Gate a b c) (pc : 0<c) (oc : IsOdd c) (lim : c<2^w) :
    Model w k h T (c::l) := by
  obtain ⟨x,A,rec₀,policy⟩ := src
  obtain ⟨va,vb,s,t,p,q,r,eq⟩ := record_step rec₀ ha hb g
  refine ⟨x,put A c (anchor c),?_,?_⟩
  · intro z hz
    by_cases e : z=c
    · rw [e,put_here]
      exact ⟨anchor_valid pc lim h,_,anchor_val _ _ _⟩
    rw [put_other _ _ e]
    exact rec₀ z (item hz e)
  intro y sm bd
  obtain ⟨m,out⟩ := policy y sm bd
  obtain ⟨p',q',r',fresh⟩ := target_replay va vb pc lim sm (by omega) eq
  have lo := pow_pos (width w k)
  have hi := pow_le (w_le w k)
  obtain ⟨n,cn,fn',sub,len,arrived⟩ := install out.graph out.fit
    (out.haveAll a ha) (out.haveAll b hb) (by omega) (by omega) fresh
  have mem := arrived.member pc oc cn
  refine ⟨n,cn,fn',?_,?_,?_⟩
  · have := out.length
    rw [List.length_cons];omega
  · intro z ht hz
    by_cases e : z=c
    · rwa [e]
    exact extend_one sub (out.done z ht (item hz e))
  intro z hz
  by_cases e : z=c
  · rw [e,put_here]
    exact anchor_have mem y h
  rw [put_other _ _ e]
  exact (out.haveAll z (item hz e)).extend sub

theorem extra_step (src : Model w k h T l) (le : h+1≤k) (ha : a∈1::l) (hb : b∈1::l)
    (g : Gate a b c) (oc : IsOdd c) (extra : c∉T) : Model w k (h+1) T (c::l) := by
  obtain ⟨x,A,rec₀,policy⟩ := src
  obtain ⟨va,vb,s,t,p,q,r,eq⟩ := record_step rec₀ ha hb g
  obtain ⟨x',ag,i,match₀⟩ := join_choice s t va vb oc eq
  have valid := join_ok va vb s t
  refine ⟨x',put A c (join h s t (A a) (A b)),?_,?_⟩
  · intro z hz
    by_cases e : z=c
    · rw [e,put_here]
      exact ⟨valid,i,match₀⟩
    obtain ⟨old,j,repr⟩ := rec₀ z (item hz e)
    rw [put_other _ _ e]
    refine ⟨old_ok old,(-x' h).toNat+j,?_⟩
    rw [old_val old,←ag.keep,repr,Int.pow_add,Int.mul_assoc]
  intro y sm bd
  obtain ⟨m,out⟩ := policy y (extend_preserve ag sm) (fun j hj => bd j (by omega))
  obtain ⟨lo,hi⟩ := packet_limit le valid bd
  have fresh : Eqn (val h y (A a)) (val h y (A b))
      (val (h+1) y (join h s t (A a) (A b))) s t (-y h).toNat (y h).toNat 0 := by
    rw [Eqn,Int.pow_zero,Int.one_mul,join_val va vb]
  obtain ⟨n,cn,fn',sub,len,arrived⟩ := install out.graph out.fit
    (out.haveAll a ha) (out.haveAll b hb) lo hi fresh
  refine ⟨n,cn,fn',?_,?_,?_⟩
  · have := out.length
    rw [List.length_cons];omega
  · intro z ht hz
    have ne : z≠c := fun e => extra (e ▸ ht)
    exact extend_one sub (out.done z ht (item hz ne))
  intro z hz
  by_cases e : z=c
  · rw [e,put_here]
    exact arrived
  have here := item hz e
  rw [put_other _ _ e,old_val (rec₀ z here).1]
  exact ((out.haveAll z here).extend sub).raise _

#print axioms goal_step
#print axioms extra_step
end Safe.Dyad
