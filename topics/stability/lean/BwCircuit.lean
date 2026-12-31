import BwWire

/- A two-input Boolean network. The output order and duplicates are free.
   The operation acts on the two low bits and produces one bit. The
   unbounded sequence of sign-extension bits is intentional. -/
namespace SpacedBits
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

abbrev Pool := List Wire
abbrev Problem := List Word
abbrev Op := Int → Int → Int
abbrev Lib := Op → Prop

def base (d : Nat) : Pool := [fun _=>0,fun _=>1] ++ (List.range (d+1)).map raw
def gate (op : Op) (f g : Wire) : Wire := fun x => op (f x) (g x)%2

inductive Network (d : Nat) (lib : Lib) : Nat → Pool → Prop
  | start : Network d lib 0 (base d)
  | step {n : Nat} {G : Pool} {f g : Wire} {op : Op}
      (prev : Network d lib n G) (af : f∈G) (ag : g∈G) (use : lib op) :
      Network d lib (n+1) (gate op f g::G)

def haveBit (d : Nat) (G : Pool) (f : Wire) := ∃ g∈G,same d f g
def meets (d : Nat) (G : Pool) (S : Problem) (N : Nat) :=
  ∀ p∈S,∀ i, haveBit d G (output .idle p N i)
def costLE (d : Nat) (lib : Lib) (S : Problem) (N k : Nat) :=
  ∃ n G,n≤k ∧ Network d lib n G ∧ meets d G S N
def heightLE (S : Problem) (M : Nat) := ∀ p∈S, height p M
def allLut : Lib := fun _=>True

variable {d M i j k N R n : Nat} {a : Carry} {p : Word} {f g : Wire}
    {G H : Pool} {S : Problem} {lib : Lib}

theorem haveBit.congr (v : haveBit d G g) (e : same d f g) : haveBit d G f := by
  obtain ⟨z,m,h⟩:=v
  exact ⟨z,m,fun x t=>(e _ t).trans (h _ t)⟩

theorem haveBit.extend (v : haveBit d G f) (sub : G⊆H) : haveBit d H f := by
  obtain ⟨z,m,h⟩:=v
  exact ⟨z,sub m,h⟩

theorem raw_input (le : i≤d) : raw i∈base d :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)

theorem Network.inputs (net : Network d lib n G) : base d⊆G := by
  induction net with
  | start => exact List.Subset.refl _
  | step _ _ _ _ ih => exact List.subset_cons_of_subset _ ih

theorem flag_idle (net : Network d lib n G) : haveBit d G (flag .idle) := by
  exact ⟨fun _=>0,net.inputs List.mem_cons_self,fun _ _=>rfl⟩

theorem flag_neg (net : Network d lib n G) : haveBit d G (flag .neg) := by
  refine ⟨raw d,net.inputs (raw_input (Nat.le_refl _)),?_⟩
  intro x t
  rw [raw,bit,floor_small t]
  rfl

/-- Wire transfer, including circuits under any independent size or
    depth restriction, as long as output rewiring is free. -/
theorem reuse (bound : heightLE S M) (wide : cut d M≤N) (other : cut d M≤R)
    (align : N≤R ∨ cut d M<R) (old : meets d G S R) : meets d G S N := by
  intro p hp i
  obtain ⟨j,hj⟩:=replicate (bound _ hp) wide other align .idle i
  exact (old _ hp j).congr hj

theorem stable (bound : heightLE S M) (left : cut d M<N) (right : cut d M<R) :
    meets d G S N ↔ meets d G S R :=
  ⟨reuse bound (by omega) (by omega) (.inr left),reuse bound (by omega) (by omega) (.inr right)⟩

theorem monotone (bound : heightLE S M) (wide : cut d M≤N) (le : N≤R)
    (old : costLE d lib S R k) : costLE d lib S N k := by
  obtain ⟨n,G,l,net,done⟩:=old
  exact ⟨n,G,l,net,reuse bound wide (Nat.le_trans wide le) (.inl le) done⟩

theorem stable_cost (bound : heightLE S M) (left : cut d M<N) (right : cut d M<R) :
    costLE d lib S N k ↔ costLE d lib S R k := by
  constructor
  · rintro ⟨n,G,l,net,w⟩
    exact ⟨n,G,l,net,(stable bound left right).mp w⟩
  rintro ⟨n,G,l,net,w⟩
  exact ⟨n,G,l,net,(stable bound left right).mpr w⟩

def xorOp : Op := fun x y => (x+y)%2

theorem add_flag (bound : heightLE S M) (wide : cut d M≤R) (net : Network d lib n G)
    (old : meets d G S R) (allow : lib xorOp) :
    ∃ m H,m≤n+1 ∧ Network d lib m H ∧ G⊆H ∧
       ((∃ p∈S,negative p) → haveBit d H (flag .pos)) := by
  by_cases e : ∃ p∈S,negative p
  · obtain ⟨p,hp,neg⟩:=e
    obtain ⟨i,c,r⟩:=recovery_input (bound _ hp) wide neg .idle
    obtain ⟨f,hf,eq⟩:=old p hp i
    by_cases odd : c%2=1
    · have z:=net.inputs (raw_input (Nat.zero_le _))
      refine ⟨n+1,_,Nat.le_refl _,.step net hf z allow,List.subset_cons_of_subset _ (List.Subset.refl _),?_⟩
      intro _
      refine ⟨_,List.mem_cons_self,?_⟩
      intro x t
      rw [←r x t,recover,odd,Int.one_mul,eq _ t,gate,xorOp,Int.emod_emod]
    have even : c%2=0 := by omega
    refine ⟨n,G,by omega,net,List.Subset.refl _,fun _=>⟨f,hf,?_⟩⟩
    intro x t
    rw [←r x t,recover,even,Int.zero_mul,Int.add_zero]
    unfold output bit
    rw [Int.emod_emod]
    exact eq _ t
  exact ⟨n,G,by omega,net,List.Subset.refl _,fun h=>False.elim (e h)⟩

theorem at_most_one (bound : heightLE S M) (wide : cut d M≤N) (other : cut d M≤R)
    (allow : lib xorOp) (old : costLE d lib S R k) : costLE d lib S N (k+1) := by
  obtain ⟨n,G,l,net,done⟩:=old
  obtain ⟨m,H,c,run,sub,get⟩:=add_flag bound other net done allow
  refine ⟨m,H,by omega,run,?_⟩
  intro p hp i
  rcases expand (bound _ hp) wide other .idle i with ⟨j,t⟩|⟨b,neg,t⟩
  · exact ((done p hp j).extend sub).congr t
  cases b with
  | idle => exact (flag_idle run).congr t
  | neg => exact (flag_neg run).congr t
  | pos => exact (get ⟨p,hp,(neg rfl).resolve_right (by decide)⟩).congr t

#print axioms stable
#print axioms stable_cost
#print axioms monotone
#print axioms at_most_one
end SpacedBits
