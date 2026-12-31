import BiOutcome
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}


def Allowed (l:Net) := Solves l filter15 ∧ l.length≤26

theorem drop_duplicate (ok:Legal l) (dup:¬(1::labels l).Nodup) (f:Cell→Int) :
    ∃t:Net,∃c∈l,Legal t ∧ t⊆l ∧ 1::labels l⊆1::labels t ∧
       t.length+1=l.length ∧ total f l=total f t+f c:=by
  induction ok with
  | base=>exact (dup (by decide +kernel)).elim
  | @step u l old x y valid ih=>
    by_cases oldLabel:u.z∈1::labels l
    · have sub:1::labels (u::l)⊆1::labels l:=by
        intro v h
        rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        rcases List.mem_cons.mp h with rfl|h
        · exact oldLabel
        exact List.mem_cons_of_mem _ h
      exact ⟨l,u,List.mem_cons_self,old,fun _ h=>List.mem_cons_of_mem _ h,
        sub,rfl,by rw [total_cons];omega⟩
    have bad:¬(1::labels l).Nodup:=by
      intro h
      have fresh: (u.z::1::labels l).Nodup:=List.nodup_cons.mpr ⟨oldLabel,h⟩
      exact dup ((List.Perm.swap _ _ _).nodup fresh)
    obtain ⟨t,c,m,legal,part,all,len,fee⟩:=ih bad
    have sub:1::labels (u::l)⊆1::labels (u::t):=by
      intro v h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases List.mem_cons.mp (all (List.mem_cons_of_mem _ h)) with rfl|h
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have weak:u::t⊆u::l:=by
      intro v h
      rcases List.mem_cons.mp h with rfl|w
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (part w)
    exact ⟨u::t,c,List.mem_cons_of_mem _ m,.step legal (all x) (all y) valid,weak,
      sub,by rw [List.length_cons,List.length_cons,len],
      by rw [total_cons,total_cons,fee];omega⟩

theorem allowed_inputs (ok:Legal l) (m:c∈l) :
    c.ok ∧ c.x∈1::labels l ∧ c.y∈1::labels l ∧ c.z∈labels l:=by
  induction ok with
  | base=>exact (List.not_mem_nil m).elim
  | @step u l _ x y valid ih=>
    have lift {x:Int} (h:x∈1::labels l) : x∈1::labels (u::l):=by
      rcases List.mem_cons.mp h with rfl|t
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨valid,lift x,lift y,List.mem_cons_self⟩
    obtain ⟨v,a,b,d⟩:=ih h
    exact ⟨v,lift a,lift b,List.mem_cons_of_mem _ d⟩

theorem low_gain (ok:c.ok) (x:c.x∈pool) (y:c.y∈pool) (z:c.z∈pool) :
    (c.op=.plus→c.p≤span c.y+4) ∧ normalGain c≤span c.z+4:=by
  obtain ⟨mode,_,_,eq⟩:=ok
  rcases mode with ⟨_,r⟩|⟨p,_⟩
  · by_cases right:c.op=.minusR
    · simp [right,normalGain]
    rw [r,Int.pow_zero,Int.one_mul] at eq
    have xp:=Int.mul_pos (pos c.p) (show 0<c.x by have:=(small x).1;omega)
    have ne:c.y≠c.z:=by
      cases op:c.op <;>rw [op,Op.apply] at eq <;>first | contradiction | omega
    have t:∃q:Int,c.y-c.z=2^c.p*q:=by
      cases op:c.op <;>rw [op,Op.apply] at eq
      · exact ⟨-c.x,by rw [Int.mul_neg];omega⟩
      · contradiction
      exact ⟨c.x,by omega⟩
    obtain ⟨q,e⟩:=t
    have u:=v_lower e
    have e':c.z-c.y=2^c.p*(-q):=by rw [Int.mul_neg];omega
    have w:=v_lower e'
    have:=gap y z ne
    have:=gap z y (Ne.symm ne)
    rw [normalGain,ite_eq_right right]
    omega
  simp [normalGain,p]

def PoolRate (b:Int) (f:Cell→Int) (l:Net) :=
  ∀c∈l,c.ok→c.x∈pool→c.y∈pool→c.z∈pool→b+offset c≤f c

theorem PoolRate.increase {g:Cell→Int} (q:PoolRate b f l)
    (a:∀c∈l,f c≤g c) : PoolRate b g l:=
  fun c m ok x y z=>Int.le_trans (q c m ok x y z) (a c m)

theorem duplicate_bound (a:Allowed l) (dup:¬(1::labels l).Nodup) (r:PoolRate b f l) :
    l.length=26 ∧ 26*b+54≤total f l ∧ (∀c∈l,b-5≤f c):=by
  obtain ⟨t,c,m,legal,sub,all,len,fee⟩:=drop_duplicate a.1.1 dup f
  have ok:Solves t filter15:=⟨legal,fun _ h=>all (a.1.2 h)⟩
  have w:=a.2
  have p:=exact_labels ok labels25 (show t.length≤25 by omega)
  have k:t.length=25:=by
    have q:=p.length_eq
    rw [labels,List.length_map] at q
    exact q
  have poolAll:1::labels l⊆pool:=fun _ h=>(p.cons 1).subset (all h)
  have old (d:Cell) (m:d∈l) : b-5≤f d:=by
    obtain ⟨g,x,y,z⟩:=allowed_inputs a.1.1 m
    have z':=poolAll (List.mem_cons_of_mem _ z)
    have:= (low_gain g (poolAll x) (poolAll y) z').2
    have v:=r _ m g (poolAll x) (poolAll y) z'
    rw [offset,normalCarry] at v
    split at v <;>omega
  have lower (d:Cell) (m:d∈t) : b+q25 d.z+contributions cuts25 d≤f d:=by
    obtain ⟨g,x,y,z,nx,ny⟩:=inputs legal ((p.cons 1).symm.nodup labels25) m
    have x':=(p.cons 1).subset x
    have y':=(p.cons 1).subset y
    have:= (old_price g x' y' (p.subset z) nx ny).2
    have:=r _ (sub m) g x' y' (target (p.subset z))
    omega
  have hs:=all_cuts cuts25 legal p.symm.subset active25
  have main:=add_labels _ _ lower
  rw [prices_perm q25 p,k] at main
  have:=lower25
  have:=old c m
  exact ⟨by omega,by omega,old⟩

theorem duplicates (a:Allowed l) (dup:¬(1::labels l).Nodup) (r:PoolRate b f l) :
    Outcome b f l:=by
  have:= (duplicate_bound a dup r).2.1
  exact ⟨by omega,fun _=>.inl ⟨by omega,fun _=>by omega⟩⟩

#print axioms duplicate_bound
end LP.Wide
