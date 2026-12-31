import FsChoice
import FmCount

/-! Finite star-chain certificate for the all-short specialization. -/
namespace FanIn.Star
open FanIn.Mixed

/-- Cost of the actual preliminary chain, the bridge, and the program.
The stated upper bound on preliminary work appears twice, since the
bridge can spend at most one greedy gate per preliminary value. -/
def allowance (g : Nat) (rs : List Request) (r : Nat) (ls : List Layer) :=
  cost g rs+(cost g rs+1+2*(r-1))+credits ls

structure Certificate (g : Nat) (rs : List Request) (r initial : Nat)
    (ls : List Layer) (xs : List Nat) : Prop where
  star : Path g xs
  ordinary : Chain g xs
  endpoint : xs.headD 1=finish initial ls
  bound : xs.length≤allowance g rs r ls
  prescribed : List.Sublist (entries g 1 rs).reverse xs
  prefixValue : initial∈1::xs
  labels : Displayed g xs ls

variable {g initial r : Nat} {rs : List Request} {ls : List Layer}

theorem credits_eq (ls : List Layer) : credits ls=preliminary ls+paths ls := by
  induction ls with
  | nil => simp [credits,preliminary,paths]
  | cons l ls ih =>
    simp only [credits,credit,preliminary,paths,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem complete (hg : 2≤g) (good : Valid rs)
    (lo : lastValue g 1 rs≤initial) (hi : initial<g^r)
    (plan : Scheduled g (palette g rs) initial ls) (plain : Plain ls) :
    ∃ xs, Certificate g rs r initial ls xs := by
  obtain ⟨pre,p,endp,cap,stored,_⟩ := prescribe hg good
  obtain ⟨mid,h⟩ := p.bridge hg (endp ▸ lo : pre.headD 1≤initial) hi
  have known := (palette_present stored).keep h.keep
  obtain ⟨out,f,seen⟩ := stack hg h.path h.endpt known plan plain
  refine ⟨out,f.path,f.path.chain,f.endpt,?_,stored.trans (h.keep.trans f.keep).sublist,
    f.saved h.current,seen⟩
  unfold allowance
  have total := (h.thenDo f).cost
  omega

theorem Planned.certificate (hg : 2≤g) (good : Valid rs)
    (room : g^cost g rs≤initial) (hi : initial<g^r)
    (plan : Planned g initial rs ls) : ∃ xs, Certificate g rs r initial ls xs := by
  obtain ⟨_,_,eq,_,_,bound⟩ := prescribe hg good
  rw [eq] at bound
  exact complete hg good (Nat.le_trans bound room) hi plan.ready.1 plan.ready.2

theorem Planned.builds (hg : 2≤g) (good : Valid rs)
    (room : g^cost g rs≤initial) (hi : initial<g^r)
    (plan : Planned g initial rs ls) :
    Builds g (finish initial ls) (allowance g rs r ls) := by
  obtain ⟨xs,h⟩ := plan.certificate hg good room hi
  exact ⟨xs,h.ordinary,h.endpoint,h.bound⟩

end FanIn.Star
