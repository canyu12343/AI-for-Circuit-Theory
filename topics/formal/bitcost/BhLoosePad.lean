import BhLooseMain
namespace LP.Loose
open WordBits WordBits.Lowpass

set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

variable {q:Bool} {n:Nat} {f:Cell→Int} {l:Net} {c:Cell} {a:Int→Nat} {H:List Nat} {x:Int}

def Raised (n:Nat) (a:Int→Nat) :=
  ∀x:Int,Good 11 x→position n x≤a x

def padCarry (a:Int→Nat) (c:Cell) : Int :=
  if a c.x+c.p<a c.z+c.r ∧ a c.y<a c.z+c.r then 1 else 0

def padCost (a:Int→Nat) (c:Cell) : Int :=
  (a c.z:Int)+1+c.r-maxGain c (a c.y) (a c.z)-padCarry a c

def long (a:Int→Nat) (c:Cell) := c.op=.plus ∧ a c.y<c.p

theorem gain_cap (a:Int→Nat) (c:Cell) : maxGain c (a c.y) (a c.z)≤a c.z:=by
  unfold maxGain;split
  · omega
  split <;>omega

theorem nonnegative (a:Int→Nat) (c:Cell) : 0≤padCost a c:=by
  have:=gain_cap a c
  rw [padCost,padCarry]
  split <;>omega

theorem short_limit (h:¬long a c) : maxGain c (a c.y) (a c.z)≤normalGain c:=by
  unfold long at h
  cases m:c.op
  · have p:c.p≤a c.y:=Nat.le_of_not_gt (fun v=>h ⟨m,v⟩)
    simp [maxGain,normalGain,m,p];omega
  · simp [maxGain,normalGain,m]
  simp [maxGain,normalGain,m];omega

theorem Raised.guarantee (r:Raised n a) (h:8≤n) (s:Good 11 x) :
    n+width x.toNat≤a x+1:=by
  have p:=r x s
  have t:=scaled s h
  rw [position] at p;omega

theorem pad_price (s:Clean c) (r:Raised n a) (h:8≤n) (k:¬long a c)
    (u:n+width c.x.toNat+bump q c.x≤a c.x+1)
    (v:n+width c.y.toNat+bump q c.y≤a c.y+1) :
    (n:Int)+value q c≤padCost a c:=by
  have z:=r.guarantee h s.out
  have g:=short_limit k
  rw [value,padCost,padCarry]
  split <;> split <;>omega

theorem pad_normal (s:Clean c) (r:Raised n a) (h:8≤n) (k:¬long a c) :
    floorCost n c≤padCost a c:=by
  rw [floor_value]
  apply pad_price s r h k
  · simpa [bump] using r.guarantee h s.left
  simpa [bump] using r.guarantee h s.right

theorem long_fact (s:Clean c) (r:Raised n a) (h:8≤n) (k:long a c) :
    n≤10 ∧ carry n c=0 ∧ dropped (selected n) c=true:=by
  have t:=r c.y s.right
  rw [position] at t
  have e:=k.2
  obtain ⟨u,g,m,j,_⟩:=disjoint_price s h k.1 (by omega)
  refine ⟨u,g,?_⟩
  by_cases b:9≤n
  · rw [selected,decide_eq_true b];exact j (.inl b)
  rw [selected,decide_eq_false b];exact m

theorem pad_raise (s:Clean c) (r:Raised n a) (h:8≤n)
    (drop:dropped (selected n) c=true) (cost:padCost a c≤0) :
    n+width c.z.toNat+1≤a c.z+1:=by
  have lng:long a c:=by
    apply Classical.byContradiction
    intro k
    have:=pad_normal s r h k
    have:=fair_ordinary s drop n
    omega
  have base:=(long_fact s r h lng).2.1
  have mx:=scaled s.left h;have my:=scaled s.right h;have mz:=scaled s.out h
  have px:=r c.x s.left;have py:=r c.y s.right
  rw [position] at px py
  have:=gain_cap a c
  rw [padCost,padCarry] at cost
  rw [carry] at base
  split at cost <;> split at base <;>omega

theorem reads_drop (p:Frame q l H) (ne:1027∉H)
    (r:x∈1::labels l) (k:x∈extra q) :
    ∃u∈l,dropped q u=true ∧ u.z=x:=by
  have ne1:1∉extra q:=by cases q <;>decide +kernel
  obtain ⟨u,m,rfl⟩:=List.mem_map.mp ((List.mem_cons.mp r).resolve_left (fun eq=>ne1 (eq ▸ k)))
  obtain ⟨v,vm,e⟩:=List.mem_map.mp k
  have mem:u.z.toNat∈subgroup q:=by rw [←e];simpa
  by_cases t:u.z.toNat=1027
  · cases d:dropped q u
    · have w:=p.perm.subset (out_keep.mpr ⟨u,m,d,t⟩)
      exact (ne ((List.mem_append.mp w).resolve_left (by decide +kernel))).elim
    exact ⟨u,m,d,rfl⟩
  exact ⟨u,m,dropped_iff.mpr ⟨mem,fun a=>(t a).elim⟩,rfl⟩

theorem raised_parent (h:8≤n) (r:Raised n a) (p:Frame (selected n) l H) (ne:1027∉H)
    (dead:Dead (selected n) f l) (cost:∀c∈l,padCost a c≤f c)
    (src:x∈1::labels l) (valid:Good 11 x) :
    n+width x.toNat+bump (selected n) x≤a x+1:=by
  rw [bump];split
  · next b=>
    obtain ⟨d,m,t,rfl⟩:=reads_drop p ne src b.2
    have s:=all_clean p.original.1 p.fit p.distinct d m
    have y:=cost d m
    rw [dead d m t] at y
    exact pad_raise s r h t y
  exact r.guarantee h valid

theorem padding_rule (s:Feasible l) (h:8≤n) (r:Raised n a)
    (cost:∀c∈l,padCost a c≤f c) : Rule (selected n) n f l:=by
  have clean:=all_clean s.1.1 s.2.1 s.2.2
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · intro k;rw [selected,decide_eq_false_iff_not] at k;omega
  · intro d m _
    exact Int.le_trans (nonnegative a d) (cost d m)
  · intro hi d m drop
    have no:¬long a d:=by intro b;have:=(long_fact (clean _ m) r h b).1;omega
    exact Int.le_trans (fair_ordinary (clean d m) drop _) (Int.le_trans
      (pad_normal (clean d m) r h no) (cost d m))
  · intro d m drop
    have no:¬long a d:=by
      intro b;have:=(long_fact (clean _ m) r h b).2.2
      rw [drop] at this;contradiction
    exact Int.le_trans (pad_normal (clean d m) r h no) (cost d m)
  intro H p ne dead d m
  obtain ⟨v,drop⟩:=trim_iff.mp m
  have no:¬long a d:=by
    intro b;have:=(long_fact (clean _ v) r h b).2.2
    rw [drop] at this;contradiction
  have t:=clean d v
  obtain ⟨_,x,y,_⟩:=inputs s.1.1 s.2.2 v
  exact Int.le_trans (pad_price t r h no (raised_parent h r p ne dead cost x t.left)
    (raised_parent h r p ne dead cost y t.right)) (cost d v)

theorem padded_network (s:Feasible l) (h:8≤n) (r:Raised n a)
    (cost:∀c∈l,padCost a c≤f c) : Outcome n f l:=
  relaxed s (padding_rule s h r cost)

#print axioms padded_network
end LP.Loose
