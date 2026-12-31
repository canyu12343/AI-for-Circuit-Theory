import MCBranch

/- Mark the two operands and the fixed target as the three groups.
This file converts between a gate on cleared integers and a dyadic zero
equation, so that the private-shift theorem applies directly. -/
namespace Safe.Dyad
open Gap Safe.Block

structure Leaf where
  c : Int
  d : Vec
  g : Group

def tag (s : Bool) (g : Group) (z : Piece) : Leaf := ⟨flip s z.c,z.d,g⟩
def body (L R : Packet) (s t : Bool) (c : Int) :=
  (⟨-c,fun _ => 0,Group.root⟩:Leaf)::
  (L.map (tag s Group.left) ++ R.map (tag t Group.right))
def privatePair (p q : Int) : Group → Int
  | .root => 0
  | .left => p
  | .right => q
abbrev weights (h : Nat) (x : Vec) (δ : Group → Int) :=
  expo (List.range h) Leaf.g Leaf.d x δ

variable {x y : Vec} {w h D p q r : Nat} {L R : Packet} {s t : Bool}
    {c k : Int} {δ : Group → Int}

theorem clip_tag {z : Piece} (ok : proper w h z) (s : Bool) {g : Group} (ng : g≠Group.root) :
    (-(2:Int)^w < (tag s g z).c ∧ (tag s g z).c < 2^w) ∧
    ∀ i, 0≤(tag s g z).d i ∧ (tag s g z).d i≤1 ∧
      ((tag s g z).g=Group.root → (tag s g z).d i=0) := by
  refine ⟨?_,fun i => ⟨(ok.2.2 i).1,(ok.2.2 i).2.1,fun e => (ng e).elim⟩⟩
  have := flip_pm s z.c
  obtain ⟨lo,hi,_⟩ := ok
  simp only [tag];omega

theorem body_shape (a : Valid w h L) (b : Valid w h R) (s t : Bool) (pc : 0<c) (hi : c<2^w) :
    (∀ z∈body L R s t c, -(2:Int)^w<z.c ∧ z.c<2^w) ∧
    (body L R s t c).length≤2^(h+1)+1 ∧ Paths (body L R s t c) Leaf.g Leaf.d := by
  have good (z : Leaf) (hz : z∈body L R s t c) :
      (-(2:Int)^w<z.c ∧ z.c<2^w) ∧ ∀ i, 0≤z.d i ∧ z.d i≤1 ∧
        (z.g=Group.root → z.d i=0) := by
    rcases List.mem_cons.mp hz with e|rest
    · rw [e]
      exact ⟨by simp only;omega,fun _ => by simp⟩
    rcases List.mem_append.mp rest with hl|hr
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      exact clip_tag (a.2 _ hv) _ (by intro eq;cases eq)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact clip_tag (b.2 _ hv) _ (by intro eq;cases eq)
  refine ⟨fun z hz => (good z hz).1,?_,fun z hz => (good z hz).2⟩
  simp only [body,List.length_cons,List.length_append,List.length_map,Nat.pow_succ]
  have := a.1
  have := b.1
  omega

theorem weight_tag (x : Vec) (h : Nat) (z : Piece) (s : Bool) {g : Group}
    (e : δ g+k=offset x h+(p:Int)) :
    weights h x δ (tag s g z)+k=expo₀ h x z+offset x h+(p:Int) := by
  simp only [weights,expo,tag,expo₀]
  omega

theorem tagged_sum (a : Valid w h L) (s : Bool) {g : Group}
    (e : δ g+k=offset x h+(p:Int)) :
    tally Leaf.c (weights h x δ) k (L.map (tag s g))=2^p * flip s (val h x L) := by
  induction L with
  | nil => simp [val,tally,flip]
  | cons z L ih =>
    obtain ⟨hz,ht⟩ := List.forall_mem_cons.mp a.2
    have tail := ih ⟨by have := a.1;rw [List.length_cons] at this;omega,ht⟩
    have ex : (weights h x δ (tag s g z)+k).toNat =
        (expo₀ h x z+offset x h).toNat+p := by
      rw [weight_tag _ _ _ _ e]
      have := valid_clear hz x
      omega
    unfold val at tail ⊢
    rw [List.map_cons,tally,tally,tail,ex,Int.pow_add,flip_add,flip_product]
    simp only [tag];grind

theorem tagged_clear (a : Valid w h L) (s : Bool) {g : Group}
    (e : δ g+k=offset x h+(p:Int)) :
    clearance (weights h x δ) (L.map (tag s g)) k := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  rw [weight_tag _ _ _ _ e]
  have := valid_clear (a.2 _ hv) x
  omega

theorem evaluated (a : Valid w h L) (b : Valid w h R) (s t : Bool) (c : Int)
    (root : δ Group.root=0) (left : δ Group.left+k=offset x h+(p:Int))
    (right : δ Group.right+k=offset x h+(q:Int)) :
    tally Leaf.c (weights h x δ) k (body L R s t c) =
      -c*2^k.toNat + (2^p*flip s (val h x L)+2^q*flip t (val h x R)) := by
  rw [body,tally,tally_append,tagged_sum a _ left,tagged_sum b _ right]
  simp only [weights,expo,dot_root,root,Int.add_zero,Int.zero_add]

theorem to_zero (a : Valid w h L) (b : Valid w h R)
    (e : Eqn (val h x L) (val h x R) c s t p q r) :
    ∃ δ : Group → Int, Zero Leaf.c (weights h x δ) (body L R s t c) := by
  let pot := privatePair (offset x h+p-r) (offset x h+q-r)
  have root : pot Group.root=0 := rfl
  have left : pot Group.left+r=offset x h+p := by simp [pot,privatePair]
  have right : pot Group.right+r=offset x h+q := by simp [pot,privatePair]
  refine ⟨pot,r,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with eq|rest
    · rw [eq]
      simp [weights,expo,dot_root,root]
    rcases List.mem_append.mp rest with ok|ok
    · exact tagged_clear a s left z ok
    · exact tagged_clear b t right z ok
  rw [evaluated a b _ _ _ root left right]
  unfold Eqn at e
  rw [e]
  simp [Int.neg_mul,Int.mul_comm];omega

theorem raise_zero {α : Type} {A : List α} {c e : α → Int}
    {k K : Int} (hk : k≤K) (co : clearance e A k) :
    tally c e K A=2^(K-k).toNat*tally c e k A := by
  induction A with
  | nil => simp [tally]
  | cons z L ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp co
    have a : (e z+K).toNat=(K-k).toNat+(e z+k).toNat := by omega
    rw [tally,tally,ih tail,a,Int.pow_add]
    grind

theorem from_zero (a : Valid w h L) (b : Valid w h R) (root : δ Group.root=0)
    (e : Zero Leaf.c (weights h x δ) (body L R s t c)) :
    ∃ p q r, Eqn (val h x L) (val h x R) c s t p q r := by
  obtain ⟨k,clear,zero⟩ := e
  let K := max (max k 0) (max (offset x h-δ Group.left) (offset x h-δ Group.right))
  have hi : k≤K := by unfold K;omega
  have pair (i : Group) (le : offset x h-δ i≤K) :
      ∃ p : Nat, δ i+K=offset x h+(p:Int) :=
    ⟨(δ i+K-offset x h).toNat,by omega⟩
  obtain ⟨p,hl⟩ := pair Group.left (by unfold K;omega)
  obtain ⟨q,hr⟩ := pair Group.right (by unfold K;omega)
  have lifted := raise_zero (c:=Leaf.c) hi clear
  rw [zero,Int.mul_zero,evaluated a b _ _ _ root hl hr,Int.neg_mul,Int.mul_comm c] at lifted
  exact ⟨p,q,K.toNat,by unfold Eqn;omega⟩

theorem target_replay (a : Valid w h L) (b : Valid w h R) (pc : 0<c) (hi : c<2^w)
    (sm : Preserve (List.range h) D x y) (wide : w+h≤D)
    (e : Eqn (val h x L) (val h x R) c s t p q r) :
    ∃ p q r, Eqn (val h y L) (val h y R) c s t p q r := by
  have keep : Preserve (List.range h) (w+h) x y := by
    intro a ha lo hi
    exact sm a ha (by omega) (by omega)
  obtain ⟨clip,count,path⟩ := body_shape a b s t pc hi
  obtain ⟨pot,vanish⟩ := to_zero a b e
  obtain ⟨pot',root,fresh⟩ := Block.target clip count path keep vanish
  exact from_zero a b root fresh

#print axioms target_replay
end Safe.Dyad
