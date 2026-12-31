import SqGridSpec

namespace Single.Square.Avoid
variable {α β γ:Type} {s:List Nat} {a b f:Nat→Int} {x y:Nat→Nat} {i:Nat}

/-- One prohibited value per constraint leaves a choice among m+1
    consecutive nonnegative integers. -/
theorem pick (cs:List α) (bad:α→Nat→Prop)
    (once:∀c u v,bad c u→bad c v→u=v) :
    ∃k,k≤cs.length ∧ ∀c∈cs,¬bad c k:=by
  classical
  let block:α→Nat:=fun c=>if h:∃u,bad c u then h.choose else 0
  have unique (c:α) (u:Nat) (hu:bad c u) : block c=u:=by
    have ex:∃v,bad c v:=⟨u,hu⟩
    rw [show block c=ex.choose by simp only [block,dite_eq_left ex]]
    exact once c _ _ ex.choose_spec hu
  apply Classical.byContradiction
  intro no
  have sub:List.range (cs.length+1)⊆cs.map block:=by
    intro k m
    have le:k≤cs.length:=Nat.le_of_lt_succ (List.mem_range.mp m)
    apply Classical.byContradiction;intro miss
    exact no ⟨k,le,fun c mc h=>miss (List.mem_map.mpr ⟨c,mc,unique c _ h⟩)⟩
  have count:=List.nodup_range.length_le_of_subset sub
  rw [List.length_range,List.length_map] at count
  omega

def score (s:List Nat) (x:Nat→Nat) (a:Nat→Int) : Int:=
  (s.map fun i=>a i*(x i:Int)).sum

theorem step (i:Nat) (s:List Nat) (x:Nat→Nat) (a:Nat→Int) :
    score (i::s) x a=a i*(x i:Int)+score s x a:=rfl

theorem congr (h:∀i∈s,x i=y i) (a:Nat→Int) : score s x a=score s y a:=by
  unfold score
  apply congrArg List.sum
  exact List.map_congr_left (fun i m=>by rw [h i m])

/-- Avoid every nonzero restricted linear form. On return a vanishing
    form must vanish coefficientwise. The induction does not assume a
    solution to any simultaneous system or invoke a numerical solver. -/
theorem avoid (s:List Nat) (nd:s.Nodup) (cs:List (Nat→Int)) :
    ∃x:Nat→Nat,(∀i,x i≤cs.length) ∧
      ∀a∈cs,score s x a=0 → ∀i∈s,a i=0:=by
  induction s with
  | nil=>exact ⟨fun _=>0,fun _=>Nat.zero_le _,by simp⟩
  | cons i s ih=>
    obtain ⟨fresh,clean⟩:=List.nodup_cons.mp nd
    obtain ⟨x,small,keep⟩:=ih clean
    let bad: (Nat→Int)→Nat→Prop:=fun a k=>a i≠0 ∧ a i*(k:Int)+score s x a=0
    have once:∀a u v,bad a u→bad a v→u=v:=by
      rintro a u v ⟨nz,p⟩ ⟨_,q⟩
      exact Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left nz (by omega))
    obtain ⟨k,hk,ok⟩:=pick cs bad once
    let y:=fun j=>if j=i then k else x j
    have stable:∀j∈s,y j=x j:=by
      intro j m
      have ne:j≠i:=fun h=>fresh (h ▸ m)
      simp [y,ne]
    refine ⟨y,fun j=>by unfold y;split;exact hk;exact small _,?_⟩
    intro a m eq
    rw [step,congr stable,show y i=k by simp [y]] at eq
    have zero:a i=0:=Classical.byContradiction (fun ne=>ok a m ⟨ne,eq⟩)
    rw [zero,Int.zero_mul,Int.zero_add] at eq
    exact List.forall_mem_cons.mpr ⟨zero,keep a m eq⟩

def cross (l:List α) (r:List β) (f:α→β→γ):List γ:=
  l.flatMap fun a=>r.map (f a)

theorem cross_len (l:List α) (r:List β) (f:α→β→γ) :
    (cross l r f).length=l.length*r.length:=by
  induction l with
  | nil=>simp [cross]
  | cons a l ih=>
    change (r.map (f a) ++ cross l r f).length=(l.length+1)*r.length
    rw [List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem cross_mem {l:List α} {r:List β} {u:α} {v:β} (f:α→β→γ)
    (m:u∈l) (n:v∈r) : f u v∈cross l r f:=
  List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,n,rfl⟩⟩

theorem add (s:List Nat) (x:Nat→Nat) (a b:Nat→Int) :
    score s x (fun i=>a i+b i)=score s x a+score s x b:=by
  induction s with
  | nil=>rfl
  | cons i s ih=>rw [step,step,step,ih,Int.add_mul];omega

theorem sub (s:List Nat) (x:Nat→Nat) (a b:Nat→Int) :
    score s x (fun i=>a i-b i)=score s x a-score s x b:=by
  induction s with
  | nil=>rfl
  | cons i s ih=>rw [step,step,step,ih,Int.sub_mul];omega

/-- At most |l|⁴ choices can be bad at one step. The specialized version
    below compares all ordered pairs of ordered pairs, including repeats. -/
theorem sums (s:List Nat) (nd:s.Nodup) (l:List α) (coeff:α→Nat→Int) :
    ∃x:Nat→Nat,(∀i,x i≤l.length^4) ∧
      ∀a∈l,∀b∈l,∀c∈l,∀d∈l,
      score s x (coeff a)+score s x (coeff b)=score s x (coeff c)+score s x (coeff d) →
      ∀i∈s,coeff a i+coeff b i=coeff c i+coeff d i:=by
  let plus:=fun a b i=>coeff a i+coeff b i
  let pairs:=cross l l plus
  let minus:=fun (a b:Nat→Int) i=>a i-b i
  let tests:=cross pairs pairs minus
  have card:tests.length=l.length^4:=by
    rw [show tests.length=pairs.length*pairs.length from cross_len _ _ _,
      show pairs.length=l.length*l.length from cross_len _ _ _]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
  obtain ⟨x,bound,keep⟩:=avoid s nd tests
  rw [card] at bound
  refine ⟨x,bound,?_⟩
  intro a ma b mb c mc d md eq i mi
  have code:=cross_mem minus (cross_mem plus ma mb) (cross_mem plus mc md)
  have zero:score s x (minus (plus a b) (plus c d))=0:=by
    unfold minus plus
    rw [sub,add,add,eq,Int.sub_self]
  exact Int.sub_eq_zero.mp (keep _ code zero i mi)

/-- One coordinate basis element. -/
def unit (i j:Nat) : Int := if i=j then 1 else 0

theorem unit_out (absent:i∉s) (x:Nat→Nat) : score s x (unit i)=0:=by
  induction s with
  | nil=>rfl
  | cons j s ih=>
    have ne:i≠j:=fun e=>absent (List.mem_cons.mpr (.inl e))
    rw [step,ih (fun m=>absent (List.mem_cons_of_mem _ m))]
    simp [unit,ne]

theorem unit_in (nd:s.Nodup) (present:i∈s) (x:Nat→Nat) :
    score s x (unit i)=x i:=by
  induction s with
  | nil=>simp at present
  | cons j s ih=>
    obtain ⟨fresh,clean⟩:=List.nodup_cons.mp nd
    rw [step]
    rcases List.mem_cons.mp present with rfl|m
    · rw [unit_out fresh]
      simp [unit]
    have ne:i≠j:=fun e=>fresh (e ▸ m)
    rw [ih clean m]
    simp [unit,ne]

#print axioms avoid
#print axioms sums
#print axioms unit_in
end Single.Square.Avoid
