import FsReduction
import McExact

/- The seven concrete polynomials. All four finite exclusions are named
   explicitly. No premise refers to bounded or unbounded integer programs. -/
namespace FiniteShift.Seven
open RootThree Breakpoint ParitySeven
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200

abbrev Terms := List (Int × Nat)

def row (v : Terms) : PolyZ := v.map (fun t=>(t.1,(t.2:Int)))

def val (x : Int) : Terms → Int
  | [] => 0
  | t::v => t.1 * x^t.2 + val x v

theorem at_row (v : Terms) (N : Nat) :
    atN (row v) N=(val (2^N) v:Rat) := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp only [atN,row,evalPow,List.map_cons,sigma_cons,val] at ih ⊢
    rw [ih,Rat.intCast_add,Rat.intCast_mul,←Int.pow_mul,Rat.intCast_pow]
    simp [tw,←Int.natCast_mul,Rat.zpow_natCast]

def cOne : Terms := [(1,0),(1,15)]
def cTwo : Terms := [(1,0),(1,14),(1,29)]
def c : Terms := [(1,0),(1,2),(1,14),(1,29)]
def dOne : Terms := [(1,0),(1,4)]
def dTwo : Terms := [(1,0),(1,2),(1,4)]
def d : Terms := [(1,0),(1,2),(1,4),(1,12)]
def target : Terms :=
  [(1,0),(2,2),(1,4),(2,14),(2,16),(-1,27),(1,28),(-1,31),
   (-2,33),(-1,35),(-2,39),(-2,41),(-1,51),(1,58)]

def bankRows : List PolyZ :=
  [row d,row dTwo,row dOne,row c,row cTwo,row cOne]

theorem target_poly (x : Int) : val x target=T x := by
  unfold T
  rw [cSeries,dSeries]
  simp only [target,val]
  grind

theorem rows (N : Nat) :
    Rows N 2 (targets (2^N)) (row target::bankRows) := by
  unfold targets bank bankRows
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row,target_poly]
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row,dSeries]
    simp [val,d]
    grind
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row]
    simp [D2,D1,val,dTwo]
    grind
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row]
    simp [D1,val,dOne]
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row,cSeries]
    simp [val,c]
    grind
  refine .cons (by unfold Height;decide) ?_ ?_
  · rw [at_row]
    simp [C2,C1,val,cTwo]
    grind
  refine .cons (by unfold Height;decide) ?_ .nil
  rw [at_row]
  simp [C1,val,cOne]

def FourChecks : Prop :=
  Excluded 43 0 4 bankRows (row target) ∧
  Excluded 53 0 4 bankRows (row target) ∧
  Excluded 43 1 5 bankRows (row target) ∧
  Excluded 53 1 5 bankRows (row target)

theorem lower_bound (checked : FourChecks) {N : Nat} (h : 26880<N) :
    ¬ FreeCut.Cost (targets (2^N)) (if N%2=0 then 10 else 11) := by
  obtain ⟨e43,e53,o43,o53⟩:=checked
  have nd := (witness (N:=N) (by omega)).1
  split
  next e =>
    have a : Excluded 43 (N%2) (3+1) bankRows (row target) := by rw [e];exact e43
    have b : Excluded 53 (N%2) (3+1) bankRows (row target) := by rw [e];exact e53
    have t : onset 3 2<N := by rw [show onset 3 2=2304 by decide];omega
    exact finite_lower nd (rows N) (by decide) t (by decide) a b
  next ne =>
    have e : N%2=1 := by omega
    have a : Excluded 43 (N%2) (4+1) bankRows (row target) := by rw [e];exact o43
    have b : Excluded 53 (N%2) (4+1) bankRows (row target) := by rw [e];exact o53
    have t : onset 4 2<N := by rw [show onset 4 2=26880 by decide];exact h
    exact finite_lower nd (rows N) (by decide) t (by decide) a b

theorem exact_cost (checked : FourChecks) {N : Nat} (h : 26880<N) (budget : Nat) :
    FreeCut.Cost (targets (2^N)) budget ↔ (if N%2=0 then 11 else 12)≤budget := by
  constructor
  · rintro ⟨l,c,o,len⟩
    apply Classical.byContradiction
    intro t
    apply lower_bound checked h
    exact ⟨l,c,o,by split <;> split at t <;> omega⟩
  intro bound
  obtain ⟨_,_,l,c,o,len⟩:=witness (N:=N) (by omega)
  unfold Limit at len
  exact ⟨l,c,o,by split at bound <;> split at len <;> omega⟩

#print axioms target_poly
#print axioms rows
#print axioms lower_bound
#print axioms exact_cost
end FiniteShift.Seven
