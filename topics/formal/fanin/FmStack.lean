import FmSource

/-!
Connect any finite number of levels. A schedule specifies the local
window geometry and the positions of taps in earlier layers. It contains
no assumptions about intermediate circuits or future gate deadlines.
The seed graph pays for its initial labels and the translation palettes.
-/
namespace FanIn.Mixed
open FanIn.Tail

structure Layout (g : Nat) (book : List Entry) (ls : List Layer)
    (k d W V : Nat) (b : Block) : Prop where
  grid : Packed d W b.S 0 b.gs
  dw : W≤d
  arity : ∀ c∈b.gs, c.more.length=(g-1)*c.steps
  cap : ∀ c∈b.gs, c.steps≤k
  lim : ∀ c∈b.gs, c.more.length*d+W≤V
  first : ∀ c∈b.gs, Source g book ls 0 c.first.value
  taps : ∀ c∈b.gs, ∀ z∈c.more, Source g book ls V z.value
  shifts : ∀ y∈b.terms, Source g book ls 0 y

def finish (seed : Nat) : List Layer → Nat
  | [] => seed
  | l::_ => l.answer

structure Next (g : Nat) (book : List Entry) (seed : Nat) (ls : List Layer)
    (l : Layer) : Prop where
  feed : finish seed ls=l.incoming g
  eps : l.eps≤1
  high : l.modulus g≤l.z
  budget : target g 0 l.blocks<l.modulus g
  residues : Matches g (l.R g) l.blocks
  place : ∀ b∈l.blocks, ∃ d W V, Layout g book ls l.k d W V b

def Scheduled (g : Nat) (book : List Entry) (seed : Nat) : List Layer → Prop
  | [] => True
  | l::ls => Scheduled g book seed ls ∧ Next g book seed ls l

def charge (ls : List Layer) := (ls.map Layer.charge).sum
def delay (ls : List Layer) := (ls.map Layer.delay).sum

variable {g time base seed k d W V n : Nat} {l : Layer} {ls : List Layer}
  {net out : Graph} {b : Block} {book : List Entry}

theorem Layout.physical (h : Layout g book ls k d W V b)
    (cover : Covers g net time book) (e : Extends g net out n) (le : time≤base) (p : Pools g out base ls) :
    Supplied g out base d W k V b where
  grid := h.grid
  arity := h.arity
  cap := h.cap
  lim := h.lim
  first := fun _ hm => ((h.first _ hm).ready cover e le p).basic
  taps := fun _ hc _ hz => (h.taps _ hc _ hz).ready cover e le p
  shifts := fun _ hy => ((h.shifts _ hy).ready cover e le p).basic

theorem Next.physical (h : Next g book seed ls l)
    (cover : Covers g net time book) (e : Extends g net out n) (le : time≤base) (p : Pools g out base ls) :
    StageData g out base l.k l.blocks := by
  intro b hb
  obtain ⟨d,W,V,layout⟩ := h.place _ hb
  exact ⟨d,W,V,layout.dw,layout.physical cover e le p⟩

/-- Genuine sum-gate realization, simultaneous deadlines for every pool
and values for all eligible long and short slots. -/
theorem stack (hg : 2≤g) (circuit : Circuit g net) (start : Ready net time seed)
    (cover : Covers g net time book) (h : Scheduled g book seed ls) :
    ∃ out n, n≤charge ls ∧ Extends g net out n ∧
      Ready out (time+delay ls) (finish seed ls) ∧ Pools g out (time+delay ls) ls := by
  induction ls with
  | nil => exact ⟨net,0,Nat.zero_le _,.refl circuit,start,by simp [Pools]⟩
  | cons l ls ih =>
    obtain ⟨mid,n,cap,e,x,p⟩ := ih h.1
    have task : Next g book seed ls l := h.2
    have sup := task.physical cover e (Nat.le_add_right time (delay ls)) p
    rw [task.feed] at x
    obtain ⟨out,m,costBound,f,v,bank⟩ := level hg e.legal sup task.eps task.high x
      task.budget task.residues
    have deadline :
        time+delay (l::ls)=time+delay ls+wait l.k l.r+duration l.blocks := by
      simp only [delay,Layer.delay,List.map_cons,List.sum_cons]
      omega
    refine ⟨out,n+(m+cost l.blocks),?_,e.thenDo f,?_,?_⟩
    · simp only [charge,Layer.charge,List.map_cons,List.sum_cons] at cap ⊢
      omega
    · rw [deadline]
      exact v
    · rw [deadline]
      intro a ha
      rcases List.mem_cons.mp ha with eq|old
      · subst a
        exact bank
      · exact ((p _ old).keep f).later (by omega)

end FanIn.Mixed
