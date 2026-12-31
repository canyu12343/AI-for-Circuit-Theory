import SkUnfoldCircuit
import SkTree

namespace Single
open Single.Dyadic

namespace Dyadic
variable {u v:Raw} {δ ε:Int} {t:List Nat}

/-- The unsigned exponent list at a fixed path shift.  Every use of this
    operation below has the corresponding Valid certificate. -/
def labels (u:Raw) (δ:Int) : List Nat:=u.map fun x=>(x.2+δ).toNat

theorem labels_mix (g:Gate) (u v:Raw) (δ:Int) :
    labels (g.mix u v) δ=labels u (g.dx+δ) ++ labels v (g.dy+δ):=by
  simp only [labels,Gate.mix,move,List.map_append,List.map_map,Function.comp_def,
    Int.add_assoc]

theorem labels_related (one:Valid u δ) (two:Valid u ε) :
    Related (labels u δ) (labels u ε):=by
  refine ⟨(ε-δ).toNat,(δ-ε).toNat,?_⟩
  rw [labels,labels,List.map_map,List.map_map]
  apply List.map_congr_left
  intro x m
  have:=one x m
  have:=two x m
  simp only [Function.comp_apply]
  omega

theorem labels_at_root (p:u.Perm (t.map fun (i:Nat)=>(true,(i:Int)))) :
    Valid u 0 ∧ (labels u 0).Perm t:=by
  constructor
  · intro x m
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp (p.subset m)
    simp
  have r:=p.map (fun x=>(x.2+0).toNat)
  have e:(t.map (fun (i:Nat)=>(true,(i:Int)))).map (fun x=>(x.2+0).toNat)=t:=by
    rw [List.map_map]
    conv => rhs;rw [←List.map_id t]
    apply List.map_congr_left
    intro i _
    simp
  rw [e] at r
  exact r

end Dyadic

namespace Circuit
variable {n i D:Nat} {δ:Int} {l r q:Tree}

/-- For every occurrence, the reference exponent list is the deterministic
    expansion of its physical wire. Only the path shift may change. -/
def Recorded (c:Circuit n) (q:Tree) :=
  ∀ j xs, (j,xs)∈q.trace → j<n ∧
    ∃δ:Int,Valid (c.expand (j+1)) δ ∧ xs=labels (c.expand (j+1)) δ

theorem Recorded.coherent {c:Circuit n} (h:c.Recorded q) : Coherent n q:=by
  refine ⟨fun j xs m=>(h j xs m).1,?_⟩
  intro j xs ys a b
  obtain ⟨_,_,va,rfl⟩:=h _ _ a
  obtain ⟨_,_,vb,rfl⟩:=h _ _ b
  exact labels_related va vb

theorem Recorded.join {c:Circuit n} (hi:i<n)
    (valid:Valid (c.expand (i+1)) δ)
    (eq:l.leaves++r.leaves=labels (c.expand (i+1)) δ)
    (left:c.Recorded l) (right:c.Recorded r) :
    c.Recorded (.join i l r):=by
  intro j xs m
  rw [Tree.trace,List.mem_cons,List.mem_append] at m
  rcases m with same|ml|mr
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
    exact ⟨hi,_,valid,eq⟩
  · exact left _ _ ml
  exact right _ _ mr

/-- Saturating the leaf-count bound at any wire saturates each child
    separately. This gives a perfect, labelled tree without any assumption
    on the sizes, signs or distinctness of the intermediate values. -/
theorem record (c:Circuit n) (hi:i≤n) (depth:c.level i≤D)
    (tight:(c.expand i).length=2^D) (valid:Valid (c.expand i) δ) :
    ∃q:Tree,q.leaves=labels (c.expand i) δ ∧ Perfect D q ∧ c.Recorded q:=by
  induction D generalizing i δ with
  | zero=>
    cases i with
    | zero=>
      rw [expand_zero]
      exact ⟨.leaf (0+δ).toNat,rfl,.leaf,by intro _ _ m;simp [Tree.trace] at m⟩
    | succ i=>have:=c.left_level i (by omega);omega
  | succ D ih=>
    cases i with
    | zero=>
      rw [expand_zero,List.length_cons,List.length_nil,Nat.pow_succ] at tight
      have:=Nat.two_pow_pos D
      omega
    | succ i=>
      have low:i<n:=by omega
      have ix:(c.gate i).x≤n:=Nat.le_trans (c.left_index i low) (Nat.le_of_lt low)
      have iy:(c.gate i).y≤n:=Nat.le_trans (c.right_index i low) (Nat.le_of_lt low)
      have dx:c.level (c.gate i).x≤D:=by have:=c.left_level i low;omega
      have dy:c.level (c.gate i).y≤D:=by have:=c.right_level i low;omega
      have countX:=c.expand_count ix dx
      have countY:=c.expand_count iy dy
      rw [expand_step c low,Gate.mix_length,Nat.pow_succ] at tight
      have parts:=valid
      rw [expand_step c low,Gate.mix,valid_append,valid_move,valid_move] at parts
      obtain ⟨x,lx,px,hx⟩:=ih ix dx (by omega) parts.1
      obtain ⟨y,ly,py,hy⟩:=ih iy dy (by omega) parts.2
      have e:x.leaves++y.leaves=labels (c.expand (i+1)) δ:=by
        rw [expand_step c low,labels_mix,lx,ly]
      exact ⟨.join i x y,e,.join px py,Recorded.join low valid e hx hy⟩

end Circuit

/-- At the information lower bound on depth, every physical gate
    occurrence has the same exponent pattern up to translation.
    The output leaves are exactly the target exponents, with no offset. -/
theorem unfold_of_tight {t:List Nat} {D n:Nat}
    (ht:t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i)) (len:t.length=2^D)
    (c:Circuit n) {o:Nat} (out:o≤n) (depth:c.level o≤D) (eq:c.value o=ds t) :
    c.level o=D ∧ ∃q:Tree,q.leaves.Perm t ∧ Perfect D q ∧ Coherent n q:=by
  have low:=c.minimum_depth out ht len eq
  have high:=c.expand_count out depth
  have value:=c.expand_value out
  rw [eq] at value
  have p:=Dyadic.rigid ht value (by omega)
  have tight:=p.length_eq
  rw [List.length_map,len] at tight
  obtain ⟨valid,perm⟩:=labels_at_root p
  obtain ⟨q,leaves,perfect,history⟩:=c.record out depth tight valid
  rw [←leaves] at perm
  exact ⟨Nat.le_antisymm depth low,q,perm,perfect,history.coherent⟩

#print axioms Circuit.record
#print axioms unfold_of_tight
end Single
