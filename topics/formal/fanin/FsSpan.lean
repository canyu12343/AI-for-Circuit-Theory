import FsComplete
import FsNear

/-!
The largest preliminary value has a stronger bound than one obtained
from the number of gates. Every completion appends a fixed-width word
so the digit count grows by the sum of these widths.
-/
namespace FanIn.Star
open FanIn.Mixed

def span (g : Nat) (rs : List Request) := (rs.map fun r => width g r.modulus).sum

variable {g x r initial : Nat} {rs : List Request} {ls : List Layer}

theorem cost_eq (g : Nat) (rs : List Request) : cost g rs=2*span g rs := by
  induction rs with
  | nil => simp [cost,span]
  | cons a rs ih =>
    simp only [cost,span,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

theorem store_bounds (hg : 2≤g) (x : Nat) (a : Request) (pos : 0<a.modulus) :
    g^width g a.modulus*x≤store g x a ∧
      store g x a<g^width g a.modulus*(x+1) := by
  have := Nat.lt_of_lt_of_le (adjustment_lt g x pos) (width_spec hg _).2.1
  unfold store
  rw [Nat.mul_succ]
  omega

theorem last_span (hg : 2≤g) (good : Valid rs) (x : Nat) :
    g^span g rs*x≤lastValue g x rs ∧ lastValue g x rs<g^span g rs*(x+1) := by
  induction rs generalizing x with
  | nil => simp [span,lastValue]
  | cons a rs ih =>
    obtain ⟨lo,hi⟩ := store_bounds hg x a (good a (List.mem_cons_self ..))
    obtain ⟨first,second⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h)) (store g x a)
    have eq : span g (a::rs)=span g rs+width g a.modulus := by simp [span,Nat.add_comm]
    rw [lastValue,eq,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ lo) first,
      Nat.lt_of_lt_of_le second (Nat.mul_le_mul_left _ hi)⟩

theorem prefix_bounds (hg : 2≤g) (good : Valid rs) :
    g^span g rs≤lastValue g 1 rs ∧ lastValue g 1 rs<2*g^span g rs ∧
      ∀ y∈entries g 1 rs, 0<y ∧ y<2*g^span g rs := by
  obtain ⟨lo,hi⟩ := last_span hg good 1
  rw [Nat.mul_one] at lo
  rw [Nat.mul_comm] at hi
  refine ⟨lo,hi,?_⟩
  obtain ⟨xs,p,eq,_,list,_⟩ := prescribe hg good
  intro y hy
  obtain ⟨pos,cap⟩ := p.info.1 y (List.mem_cons_of_mem _ (list.subset
    (List.mem_reverse.mpr hy)))
  exact ⟨pos,Nat.lt_of_le_of_lt (eq ▸ cap) hi⟩

def saving (g : Nat) := if g=2 then 2 else 1

theorem Path.fast_all {xs : List Nat} {h : Nat} (p : Path g xs) (hg : 2≤g)
    (base : g^h≤xs.headD 1) (lo : xs.headD 1≤x) (hi : x<g^r) :
    ∃ out, Made g xs out x (2*r-h-saving g) := by
  unfold saving
  split
  · rename_i e
    subst g
    exact p.fast_two base lo hi
  · exact p.fast hg base lo hi


/-- Total number of star steps, including the preliminary chain and
an arbitrary bridge. The right side separates the full-step, insertion
and translation counts (paths) from the high-coefficient overhead. -/
theorem tight_program (hg : 2≤g) (good : Valid rs)
    (room : lastValue g 1 rs≤initial) (hi : initial<g^r)
    (plan : Scheduled g (palette g rs) initial ls) (plain : Plain ls) :
    ∃ xs, Certificate g rs r initial ls xs ∧
      xs.length+saving g≤span g rs+2*r+preliminary ls+paths ls := by
  obtain ⟨pre,p,endp,cap,stored,_⟩ := prescribe hg good
  have start := (prefix_bounds hg good).1
  have small := (Nat.pow_lt_pow_iff_right (show 1<g by omega)).1
    (Nat.lt_of_le_of_lt (Nat.le_trans start room) hi)
  rw [←endp] at start room
  obtain ⟨mid,h⟩ := p.fast_all hg start room hi
  have known := (palette_present stored).keep h.keep
  obtain ⟨out,f,seen⟩ := stack hg h.path h.endpt known plan plain
  have total := (h.thenDo f).cost
  have save : 1≤saving g ∧ saving g≤2 := by unfold saving;split <;> omega
  rw [cost_eq] at cap
  refine ⟨out,⟨f.path,f.path.chain,f.endpt,?_,stored.trans (h.keep.trans f.keep).sublist,
    f.saved h.current,seen⟩,?_⟩
  · rw [allowance,cost_eq]
    omega
  · rw [credits_eq] at total
    omega

/-- Uniform size condition using only the list of moduli. The slack
does not depend on the prescribed residues or their randomness. -/
theorem Planned.tight (hg : 2≤g) (good : Valid rs)
    (room : 2*g^span g rs≤initial+1) (hi : initial<g^r)
    (plan : Planned g initial rs ls) :
    ∃ xs, Certificate g rs r initial ls xs ∧
      xs.length+saving g≤span g rs+2*r+preliminary ls+paths ls := by
  have bound := (prefix_bounds hg good).2.1
  exact tight_program hg good (by omega) hi plan.ready.1 plan.ready.2

end FanIn.Star
