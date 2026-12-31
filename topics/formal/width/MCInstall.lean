import MCScale

/- Installing scaled values by at most one ordinary normalized gate.
Zero values need no node. One-zero-input or repeated values can be reused. -/
namespace Safe.Dyad
open Gap
variable {a b c u v z : Int} {p q r k W : Nat} {s t : Bool} {l m : List Int}

def Rep (u a : Int) := ∃ p : Nat, u=2^p*a ∨ u= -(2^p*a)
def Have (l : List Int) (u : Int) := u=0 ∨ ∃ a∈1::l, Rep u a

theorem pool (cl : Circuit l) (ha : a∈1::l) : 0<a ∧ IsOdd a := by
  rcases List.mem_cons.mp ha with e|h
  · rw [e];exact ⟨by decide,one_odd⟩
  exact cl.good a h

theorem Rep.flip' (h : Rep u a) (s : Bool) : Rep (flip s u) a := by
  obtain ⟨p,eq⟩ := h
  exact ⟨p,by have := flip_pm s u;omega⟩

theorem Rep.raise (h : Rep u a) (q : Nat) : Rep (2^q*u) a := by
  obtain ⟨p,e⟩ := h
  refine ⟨q+p,?_⟩
  rw [Int.pow_add,Int.mul_assoc]
  rcases e with e|e
  · exact .inl (by rw [e])
  · exact .inr (by rw [e,Int.mul_neg])

theorem Have.raise (h : Have l u) (q : Nat) : Have l (2^q*u) := by
  rcases h with e|⟨a,ha,r⟩
  · exact .inl (by rw [e,Int.mul_zero])
  exact .inr ⟨a,ha,r.raise q⟩

theorem Have.negate (h : Have l u) (s : Bool) : Have l (flip s u) := by
  rcases h with e|⟨a,ha,r⟩
  · exact .inl (by simp [e,flip])
  exact .inr ⟨a,ha,r.flip' s⟩

theorem Have.extend (h : Have l u) (sub : l ⊆ m) : Have m u := by
  rcases h with e|⟨a,ha,r⟩
  · exact .inl e
  exact .inr ⟨a,List.cons_subset.mpr ⟨List.mem_cons_self,
    List.Subset.trans sub (List.subset_cons_of_subset _ (List.Subset.refl _))⟩ ha,r⟩

theorem power_unique (oa : IsOdd a) (oc : IsOdd c) (pa : 0<a)
    (e : 2^p*a=2^q*c) : a=c := by
  have hi := Int.mul_pos (pow_pos p) pa
  exact (fact hi oa rfl).2.symm.trans (fact hi oc e).2

theorem Rep.unique (pu : 0<u) (pa : 0<a) (oa : IsOdd a) (ou : IsOdd u)
    (h : Rep u a) : u=a := by
  obtain ⟨p,e⟩ := h
  have := Int.mul_pos (pow_pos p) pa
  exact power_unique ou oa pu (p:=0) (q:=p) (by rw [Int.pow_zero,Int.one_mul];omega)

theorem Have.member (pu : 0<u) (ou : IsOdd u) (cl : Circuit l) (h : Have l u) :
    u∈1::l := by
  rcases h with e|⟨a,ha,r⟩
  · omega
  obtain ⟨pa,oa⟩ := pool cl ha
  rwa [r.unique pu pa oa ou]

theorem Rep.extract (nonzero : z≠0) (lo : -(2:Int)^W<z) (hi : z<2^W) :
    ∃ c, 0<c ∧ IsOdd c ∧ c<2^W ∧ Rep z c := by
  have pos : 0<(z.natAbs:Int) := by omega
  obtain ⟨oc,e⟩ := odd_eq pos
  let k := ν (z.natAbs:Int)
  let c := core (z.natAbs:Int)
  change (z.natAbs:Int)=2^k*c at e
  have pk := pow_pos k
  have pc : 0<c := by
    by_cases h : 0<c
    · exact h
    have := Int.mul_le_mul_of_nonneg_left (by omega : c≤0) (by omega : (0:Int)≤2^k)
    omega
  have le := Int.mul_le_mul_of_nonneg_right (by omega : (1:Int)≤2^k) (by omega : 0≤c)
  exact ⟨c,pc,oc,by omega,k,by omega⟩

theorem Rep.nonzero (h : Rep z c) (pc : 0<c) : z≠0 := by
  obtain ⟨p,e⟩ := h
  have := Int.mul_pos (pow_pos p) pc
  omega

theorem one_addend (cl : Circuit l) (pc : 0<c) (oc : IsOdd c)
    (hz : Rep u c) (h : Have l u) : c∈1::l := by
  have nz := hz.nonzero pc
  obtain ⟨a,ha,p,hp⟩ := h.resolve_left nz
  obtain ⟨pa,oa⟩ := pool cl ha
  obtain ⟨q,hq⟩ := hz
  have := Int.mul_pos (pow_pos p) pa
  have := Int.mul_pos (pow_pos q) pc
  have he := power_unique oa oc pa (p:=p) (q:=q) (by omega)
  exact he ▸ ha

theorem ordinary (cl : Circuit l) (hu : Have l u) (hv : Have l v)
    (pc : 0<c) (oc : IsOdd c) (hz : Rep (u+v) c) :
    c∈1::l ∨ ∃ a∈1::l, ∃ b∈1::l, Gate a b c := by
  rcases hu with e|⟨a,ha,p,ep⟩
  · rw [e,Int.zero_add] at hz
    exact .inl (one_addend cl pc oc hz hv)
  rcases hv with e|⟨b,hb,q,eq⟩
  · rw [e,Int.add_zero] at hz
    exact .inl (one_addend cl pc oc hz (.inr ⟨a,ha,p,ep⟩))
  obtain ⟨r,er⟩ := hz
  obtain ⟨pa,oa⟩ := pool cl ha
  obtain ⟨pb,ob⟩ := pool cl hb
  have := Int.mul_pos (pow_pos p) pa
  have := Int.mul_pos (pow_pos q) pb
  have := Int.mul_pos (pow_pos r) pc
  have e : Tri (2^p*a) (2^q*b) (2^r*c) := by unfold Tri;omega
  exact .inr ⟨a,ha,b,hb,Tri.gate oa ob oc e⟩

theorem install (cl : Circuit l) (fit : Fits W l) (hu : Have l u) (hv : Have l v)
    (lo : -(2:Int)^W<z) (hi : z<2^W) (h : Eqn u v z s t p q r) :
    ∃ m, Circuit m ∧ Fits W m ∧ l⊆m ∧ m.length≤l.length+1 ∧ Have m z := by
  by_cases zero : z=0
  · exact ⟨l,cl,fit,List.Subset.refl _,by omega,.inl zero⟩
  obtain ⟨c,pc,oc,lim,rep⟩ := Rep.extract zero lo hi
  have sum := rep.raise r
  rw [←show 2^p*flip s u+2^q*flip t v=2^r*z from h] at sum
  rcases ordinary cl ((hu.negate s).raise p) ((hv.negate t).raise q) pc oc sum with
    hc|⟨a,ha,b,hb,g⟩
  · exact ⟨l,cl,fit,List.Subset.refl _,by omega,.inr ⟨c,hc,rep⟩⟩
  refine ⟨c::l,.push cl ha hb g pc oc,List.forall_mem_cons.mpr ⟨lim,fit⟩,
    List.subset_cons_of_subset _ (List.Subset.refl _),by simp,.inr ⟨c,by simp,rep⟩⟩

#print axioms install
end Safe.Dyad
