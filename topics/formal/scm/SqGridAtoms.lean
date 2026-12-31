import SqGridAvoid

namespace Single.Square

/-- A position is either a free slot or the additional point of a triple. -/
inductive Atom where
  | slot (p:Nat)
  | tip (v:Nat)
  deriving DecidableEq

namespace Web
open Atom

variable (W:Web) {i j p q:Nat} {x y z t:Atom}

def atoms := (List.range W.s).map slot ++ (List.range W.m).map tip

def block (i:Nat) := [slot (W.a i),slot (W.b i),slot (W.c i),tip i]

def coeff : Atom→Nat→Int
  | slot p => Avoid.unit p
  | tip i => fun p=>Avoid.unit (W.a i) p+Avoid.unit (W.b i) p-Avoid.unit (W.c i) p

def Has : Atom→Nat→Prop
  | slot q => fun p=>p=q
  | tip i => fun p=>p∈W.triple i

theorem atom_count : W.atoms.length=W.s+W.m:=by simp [atoms]

theorem slot_mem : slot p∈W.atoms ↔ p<W.s:=by simp [atoms]
theorem tip_mem : tip i∈W.atoms ↔ i<W.m:=by simp [atoms]

theorem slot_block : slot p∈W.block i ↔ p∈W.triple i:=by simp [block,triple]
theorem tip_block : tip j∈W.block i ↔ j=i:=by simp [block]

theorem clean : W.atoms.Nodup:=by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun h e=>h (Atom.slot.inj e))
  · apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun h e=>h (Atom.tip.inj e))
  intro x mx y my
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp mx
  obtain ⟨_,_,rfl⟩:=List.mem_map.mp my
  exact fun h=>nomatch h

theorem block_clean (hi:i<W.m) : (W.block i).Nodup:=by
  have hd:=(W.proper _ hi).2.2.2
  simpa [block] using hd

theorem block_sub (hi:i<W.m) : W.block i⊆W.atoms:=by
  obtain ⟨a,b,c,_⟩:=W.proper _ hi
  simp [block,W.slot_mem,W.tip_mem,hi,a,b,c]

theorem block_overlap (ne:i≠j) :
    W.Adj i j ↔ ∃x,x∈W.block i ∧ x∈W.block j:=by
  constructor
  · rintro ⟨_,p,pi,pj⟩
    exact ⟨slot p,W.slot_block.mpr pi,W.slot_block.mpr pj⟩
  rintro ⟨x,xi,xj⟩
  cases x with
  | slot p=>exact ⟨ne,p,W.slot_block.mp xi,W.slot_block.mp xj⟩
  | tip v=>exact (ne ((W.tip_block.mp xi).symm.trans (W.tip_block.mp xj))).elim

theorem block_linear (hi:i<W.m) (hj:j<W.m) (ne:i≠j)
    (xi:x∈W.block i) (xj:x∈W.block j) (yi:y∈W.block i) (yj:y∈W.block j) :
    x=y:=by
  cases x with
  | tip v=>exact (ne ((W.tip_block.mp xi).symm.trans (W.tip_block.mp xj))).elim
  | slot p=>
    cases y with
    | tip v=>exact (ne ((W.tip_block.mp yi).symm.trans (W.tip_block.mp yj))).elim
    | slot q=>
      exact congrArg slot (W.linear _ hi _ hj ne _ (W.slot_block.mp xi) (W.slot_block.mp xj)
        _ (W.slot_block.mp yi) (W.slot_block.mp yj))

theorem triple_bound (hi:i<W.m) (mem:p∈W.triple i) : p<W.s:=by
  obtain ⟨a,b,c,_⟩:=W.proper _ hi
  simp [triple] at mem
  omega

theorem active (mx:x∈W.atoms) : W.Has x p ↔ W.coeff x p≠0:=by
  cases x with
  | slot i=>simp [Has,coeff,Avoid.unit,eq_comm]
  | tip i=>
    have hd:=(W.proper _ (W.tip_mem.mp mx)).2.2.2
    simp [Has,coeff,Avoid.unit,triple] at *
    split <;> split <;> split <;> omega

/-- Each of the other atoms can cover at most one slot of this triple. -/
theorem marker (hi:i<W.m) (mx:x∈W.atoms) (ne:x≠tip i) :
    ∃q,∀p,p∈W.triple i → W.Has x p → p=q:=by
  cases x with
  | slot s=>exact ⟨s,fun _ _ h=>h⟩
  | tip j=>
    have hj:=W.tip_mem.mp mx
    have different:i≠j:=fun e=>ne (congrArg tip e.symm)
    by_cases h:∃q,q∈W.triple i ∧ q∈W.triple j
    · obtain ⟨q,qi,qj⟩:=h
      exact ⟨q,fun p pi pj=>W.linear _ hi _ hj different _ pi pj q qi qj⟩
    exact ⟨0,fun p pi pj=>(h ⟨p,pi,pj⟩).elim⟩

theorem skipTwo (hi:i<W.m) (p q:Nat) :
    ∃r,r∈W.triple i ∧ r≠p ∧ r≠q:=by
  have hd:=(W.proper _ hi).2.2.2
  simp at hd
  by_cases a:W.a i≠p ∧ W.a i≠q
  · exact ⟨W.a i,by simp [triple],a⟩
  by_cases b:W.b i≠p ∧ W.b i≠q
  · exact ⟨W.b i,by simp [triple],b⟩
  exact ⟨W.c i,by simp [triple],by omega⟩

theorem miss (hi:i<W.m) (mx:x∈W.atoms) (my:y∈W.atoms)
    (nx:x≠tip i) (ny:y≠tip i) :
    ∃p,p∈W.triple i ∧ ¬W.Has x p ∧ ¬W.Has y p:=by
  obtain ⟨u,uh⟩:=W.marker hi mx nx
  obtain ⟨v,vh⟩:=W.marker hi my ny
  obtain ⟨p,mp,nu,nv⟩:=W.skipTwo hi u v
  exact ⟨p,mp,fun h=>nu (uh _ mp h),fun h=>nv (vh _ mp h)⟩

theorem tip_equal (hi:i<W.m) (my:y∈W.atoms)
    (eq:∀p,p<W.s → W.coeff (tip i) p=W.coeff y p) : tip i=y:=by
  apply Classical.byContradiction;intro ne
  obtain ⟨p,mem,no,_⟩:=W.miss hi my my (Ne.symm ne) (Ne.symm ne)
  have nonzero:W.coeff (tip i) p≠0:=(W.active (W.tip_mem.mpr hi)).mp mem
  exact no ((W.active my).mpr ((eq _ (W.triple_bound hi mem)) ▸ nonzero))

theorem distinct (mx:x∈W.atoms) (my:y∈W.atoms)
    (eq:∀p,p<W.s → W.coeff x p=W.coeff y p) : x=y:=by
  cases x with
  | tip i=>exact W.tip_equal (W.tip_mem.mp mx) my eq
  | slot p=>
    cases y with
    | tip i=>exact (W.tip_equal (W.tip_mem.mp my) mx (fun _ m=>(eq _ m).symm)).symm
    | slot q=>
      have h:=eq p (W.slot_mem.mp mx)
      by_cases e:q=p
      · rw [e]
      simp [coeff,Avoid.unit,e] at h

#print axioms distinct
#print axioms block_linear
end Web
end Single.Square
