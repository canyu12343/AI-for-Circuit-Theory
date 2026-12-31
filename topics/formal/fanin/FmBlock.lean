import FmBuild

namespace FanIn.Mixed
open FanIn.Tail

/-- One block. A list of blocks is stored least significant first. -/
structure Block where
  S : Nat
  gs : List Group
  terms : List Nat

namespace Block
variable {g d k x base : Nat} {net : Graph} {b : Block}
def duration (b : Block) := b.S+b.gs.length+b.terms.length
def cost (b : Block) := sideCount b.gs+b.duration
def target (g : Nat) (x : Nat) (b : Block) :=
  radix g b.S b.gs*x + pattern g 0 b.gs + b.terms.sum

structure Prepared (g : Nat) (net : Graph) (d k : Nat) (b : Block) : Prop where
  order : Ordered b.S 0 b.gs
  valid : ∀ c∈b.gs, c.Valid g
  small : ∀ c∈b.gs, c.steps≤k
  stored : ∀ c∈b.gs, c.Stored g net d
  shifts : ∀ y∈b.terms, Ready net d y

theorem Prepared.lift {out : Graph} {n : Nat}
    (p : Prepared g net d k b) (e : Extends g net out n) :
    Prepared g out d k b :=
  ⟨p.order,p.valid,p.small,fun c h _ z => e.saved (p.stored c h _ z),
    fun _ h => e.saved (p.shifts _ h)⟩

/-- Side computations use the original tap deadline d, even when the
incoming prefix is computed much later. Nothing waits k per block. -/
theorem physical (hg : 2≤g) (circuit : Circuit g net)
    (p : Prepared g net d k b) (early : d+k≤base) (start : Ready net base x) :
    ∃ out, Extends g net out b.cost ∧
      Ready out (base+b.duration) (b.target g x) ∧
      Harvest g b.S x base out 0 b.gs := by
  obtain ⟨mid,e,side⟩ := prepare hg circuit p.valid p.small p.stored
  obtain ⟨post,f,r,labels⟩ := execute hg e.legal p.order (e.saved start)
    (fun _ h => (side _ h).later early)
  rw [block_eq p.order p.valid] at r
  obtain ⟨out,t,z⟩ := translate hg f.legal r b.terms
    (fun _ h => ((e.thenDo f).saved (p.shifts _ h)).later (by omega))
  refine ⟨out,?_,?_,Harvest.lift t labels⟩
  · simpa only [cost,duration,Nat.add_assoc,Nat.sub_zero] using (e.thenDo f).thenDo t
  · simpa only [duration,target,Nat.add_assoc,Nat.sub_zero] using z
end Block

def duration (bs : List Block) := (bs.map Block.duration).sum
def cost (bs : List Block) := (bs.map Block.cost).sum
def target (g x : Nat) : List Block → Nat
  | [] => x
  | b::bs => b.target g (target g x bs)

/-- Every label deadline is measured from the single segment origin. -/
def Recovered (g x base : Nat) (out : Graph) : List Block → Prop
  | [] => True
  | b::bs => Recovered g x base out bs ∧
      Harvest g b.S (target g x bs) (base+duration bs) out 0 b.gs

variable {g x base d k n : Nat} {net out : Graph} {bs : List Block}

theorem Recovered.lift (e : Extends g net out n)
    (h : Recovered g x base net bs) : Recovered g x base out bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih => exact ⟨ih h.1,Harvest.lift e h.2⟩

theorem segment (hg : 2≤g) (circuit : Circuit g net)
    (p : ∀ b∈bs, b.Prepared g net d k) (early : d+k≤base) (start : Ready net base x) :
    ∃ out, Extends g net out (cost bs) ∧ Ready out (base+duration bs) (target g x bs) ∧
      Recovered g x base out bs := by
  induction bs with
  | nil => exact ⟨net,.refl circuit,start,by trivial⟩
  | cons b bs ih =>
    obtain ⟨mid,e,r,recov⟩ := ih (fun _ h => p _ (List.mem_cons_of_mem _ h))
    obtain ⟨out,f,y,new⟩ := Block.physical hg e.legal ((p b (List.mem_cons_self ..)).lift e)
      (by omega) r
    refine ⟨out,?_,?_,Recovered.lift f recov,new⟩
    · simpa only [cost,List.map_cons,List.sum_cons,Nat.add_comm b.cost] using e.thenDo f
    · simpa only [duration,target,List.map_cons,List.sum_cons,Nat.add_comm b.duration,
        Nat.add_assoc] using y

end FanIn.Mixed
