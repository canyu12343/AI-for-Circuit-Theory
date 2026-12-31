import GtListing

namespace Fixed.Tri.Sweep.Ledger

/-- Physical socket tags. The free input is not a gate. -/
inductive Tag
  | unit | seed | f | g | k | y | x
  | lo | hi | common | pair | left | right
  | pad | lock | result
  deriving DecidableEq

abbrev Port := Tag × Nat

def count (m : Nat) : Tag → Nat
  | .unit => 0
  | .seed => 2*m+3
  | .f | .g | .k | .lo | .hi | .pad => 4*m+15
  | .y | .x | .pair | .lock => m
  | .common => 1
  | .left | .right | .result => 2*m

def layer : Tag → Nat
  | .unit => 0
  | .seed | .f | .g | .k | .y | .x => 1
  | .lo | .hi | .common | .pair | .left | .right => 2
  | .pad | .lock | .result => 3

def tags : List Tag :=
  [.seed,.f,.g,.k,.y,.x,.lo,.hi,.common,.pair,.left,.right,.pad,.lock,.result]

def ports (m : Nat) := tags.flatMap fun t => (List.range (count m t)).map (Prod.mk t)

def unit : Port := (.unit,0)
def varX (i : Nat) : Port := if i=0 then (.seed,2) else (.x,i-1)
def varV (j : Nat) : Port := if j%2=0 then varX (j/2) else (.y,j/2)

def parents : Port → Port × Port
  | (.unit,_) | (.seed,_) | (.f,_) | (.g,_) | (.k,_) | (.y,_) | (.x,_) => (unit,unit)
  | (.lo,i) => ((.seed,owner i),(.f,i))
  | (.hi,i) => ((.g,i),(.k,i))
  | (.common,_) => ((.seed,0),(.seed,1))
  | (.pair,i) => (varX i,(.y,i))
  | (.left,j) => (varV j,varV j)
  | (.right,j) => (varX (j/2+1),(.seed,j+3))
  | (.pad,i) => ((.lo,i),(.hi,i))
  | (.lock,i) => ((.common,0),(.pair,i))
  | (.result,j) => ((.left,j),(.right,j))

variable {m i j : Nat} {a : Port}

theorem ports_len (m : Nat) : (ports m).length=36*m+94 := by
  simp only [ports,tags,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_range,List.length_nil,count]
  omega

theorem activity : a∈ports m ↔ a.2<count m a.1 := by
  obtain ⟨t,i⟩:=a
  simp only [ports,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨b,_,j,h,rfl,rfl⟩
    exact h
  intro hi
  have z : t∈tags := by
    cases t <;> first | exact False.elim (Nat.not_lt_zero i hi) | decide
  exact ⟨_,z,i,hi,rfl,rfl⟩

theorem ports_unique (m : Nat) : (ports m).Nodup := by
  have gen (l : List Tag) (h : l.Nodup) :
      (l.flatMap fun t => (List.range (count m t)).map (Prod.mk t)).Nodup := by
    induction l with
    | nil => simp
    | cons t l ih =>
      obtain ⟨hn,nd⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_,ih nd,?_⟩
      · exact List.pairwise_map.mpr (List.nodup_range.imp (fun n e => n (congrArg Prod.snd e)))
      intro v u w y e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
      obtain ⟨b,hb,x⟩ := List.mem_flatMap.mp y
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp x
      have eq : t=b := congrArg Prod.fst e
      exact hn (eq.symm ▸ hb)
  exact gen tags (by decide)

theorem valid (ha : a∈ports m) :
    (parents a).1∈unit::ports m ∧ (parents a).2∈unit::ports m := by
  have hw := activity.mp ha
  obtain ⟨t,i⟩:=a
  have vx (k : Nat) (hk : k≤m) : varX k∈unit::ports m := by
    apply List.mem_cons_of_mem
    rw [activity]
    unfold varX
    split <;> simp only [count] <;> omega
  have vv (k : Nat) (hk : k<2*m) : varV k∈unit::ports m := by
    unfold varV
    split
    · exact vx _ (by omega)
    apply List.mem_cons_of_mem
    rw [activity]
    simp only [count]
    omega
  cases t <;> simp only [count] at hw
  all_goals try exact ⟨List.mem_cons_self,List.mem_cons_self⟩
  all_goals constructor <;> simp only [parents]
  all_goals first
    | exact vx _ (by omega)
    | exact vv _ (by omega)
    | exact List.mem_cons_of_mem _ (activity.mpr (op_range hw))
    | exact List.mem_cons_of_mem _ (activity.mpr (by simp only [count];omega))

theorem lower_layer (ha : a∈ports m) :
    layer (parents a).1.1<layer a.1 ∧ layer (parents a).2.1<layer a.1 ∧ layer a.1≤3 := by
  have hw := activity.mp ha
  obtain ⟨t,i⟩:=a
  have vx (k : Nat) : layer (varX k).1=1 := by unfold varX;split <;> rfl
  have vv (k : Nat) : layer (varV k).1=1 := by
    unfold varV
    split
    · exact vx _
    rfl
  cases t <;> first | exact False.elim (Nat.not_lt_zero i hw) | skip
  all_goals simp only [parents,vx,vv] <;> decide

#print axioms ports_len
#print axioms ports_unique
#print axioms valid
#print axioms lower_layer
end Fixed.Tri.Sweep.Ledger
