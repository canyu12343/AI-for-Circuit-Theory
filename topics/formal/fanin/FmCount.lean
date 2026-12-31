import FmStack

/-! Additive bookkeeping identities, including the exact cost of all
off-path work. Neither division nor rounding is used in the proof. -/
namespace FanIn.Mixed

def heads (bs : List Block) := (bs.map fun b => b.gs.length).sum
def terms (bs : List Block) := (bs.map fun b => slots b.gs).sum
def paths (ls : List Layer) := (ls.map fun l => duration l.blocks).sum
def groups (ls : List Layer) := (ls.map fun l => heads l.blocks).sum
def positions (ls : List Layer) := (ls.map fun l => terms l.blocks).sum
def preliminary (ls : List Layer) := (ls.map fun l => 2*l.r+1).sum
def overhead (ls : List Layer) := (ls.map fun l => wait l.k l.r).sum

variable {g seed k d W V : Nat} {b : Block} {book : List Entry} {ls : List Layer}

theorem Layout.balance (h : Layout g book ls k d W V b) :
    b.S=slots b.gs*d ∧
    (g-1)*b.cost+b.gs.length=(g-1)*b.duration+slots b.gs := by
  have eq := slot_account (h.grid.valid h.dw h.arity)
  refine ⟨by simpa using h.grid.height,?_⟩
  rw [Block.cost,Nat.mul_add]
  omega

theorem blocks_balance {bs : List Block}
    (h : ∀ b∈bs, ∃ d W V, Layout g book ls k d W V b) :
    (g-1)*cost bs+heads bs=(g-1)*duration bs+terms bs := by
  induction bs with
  | nil => simp [cost,heads,duration,terms]
  | cons b bs ih =>
    obtain ⟨_,_,_,layout⟩ := h b (List.mem_cons_self ..)
    have one := layout.balance.2
    have old := ih (fun _ mem => h _ (List.mem_cons_of_mem _ mem))
    simp only [cost,heads,duration,terms,List.map_cons,List.sum_cons,Nat.mul_add] at old ⊢
    omega

theorem Scheduled.size (h : Scheduled g book seed ls) :
    (g-1)*charge ls+groups ls=(g-1)*(paths ls+preliminary ls)+positions ls := by
  induction ls with
  | nil => simp [charge,groups,paths,preliminary,positions]
  | cons l ls ih =>
    have now := blocks_balance h.2.place
    have past := ih h.1
    simp only [charge,Layer.charge,groups,paths,preliminary,positions,List.map_cons,
      List.sum_cons,Nat.mul_add] at past ⊢
    omega

theorem depth_account (ls : List Layer) : delay ls=paths ls+overhead ls := by
  induction ls with
  | nil => simp [delay,paths,overhead]
  | cons l ls ih =>
    simp only [delay,Layer.delay,paths,overhead,List.map_cons,List.sum_cons] at ih ⊢
    omega

end FanIn.Mixed
