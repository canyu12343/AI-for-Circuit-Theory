import BiVal
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

def reads (h:Int) (c:Cell) := c.x=h ∨ c.y=h
def useful (l:Net) (h:Int) := ∃c∈l,reads h c

structure Outlier (l:Net) (a:Cell) : Prop where
  ok:Legal l
  mem:a∈l
  high:2048≤a.z
  perm:(labels l).Perm (a.z::filter15)

theorem no_return (ok:Legal l) (nd:(1::labels l).Nodup)
    (mc:c∈l) (ma:a∈l) (use:reads a.z c) : c.z≠a.x ∧ c.z≠a.y:=by
  induction ok with
  | base=>exact (List.not_mem_nil mc).elim
  | @step u t prev x y _ ih=>
    have h:(1::u.z::labels t).Nodup:=nd
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp ((List.Perm.swap _ _ _).nodup h)
    rcases List.mem_cons.mp ma with same|m
    · subst a
      rcases List.mem_cons.mp mc with same|m
      · subst c
        rcases use with e|e
        · exact (fresh (e ▸ x)).elim
        exact (fresh (e ▸ y)).elim
      have info:=inputs prev rest m
      rcases use with e|e
      · exact (fresh (e ▸ info.2.1)).elim
      exact (fresh (e ▸ info.2.2.1)).elim
    rcases List.mem_cons.mp mc with same|m'
    · subst c
      have info:=inputs prev rest m
      exact ⟨fun e=>fresh (e.symm ▸ info.2.1),fun e=>fresh (e.symm ▸ info.2.2.1)⟩
    exact ih rest m' m

variable (o:Outlier l a)
include o

theorem Outlier.distinct : (1::labels l).Nodup:=by
  have excl:a.z∉pool:=by
    intro u;have:=(small u).2.2.1;have:=o.high;omega
  have e:(a.z::1::filter15).Nodup:=List.nodup_cons.mpr ⟨excl,labels25⟩
  exact (o.perm.symm.cons 1).nodup ((List.Perm.swap _ _ _).nodup e)

theorem Outlier.inPool {u:Int} (m:u∈1::labels l) (ne:u≠a.z) : u∈pool:=by
  rcases List.mem_cons.mp ((o.perm.cons 1).subset m) with rfl|k
  · exact List.mem_cons_self
  exact target ((List.mem_cons.mp k).resolve_left ne)

theorem Outlier.label {u:Int} (m:u∈labels l) (ne:u≠a.z) : u∈filter15:=
  (List.mem_cons.mp (o.perm.subset m)).resolve_left ne

theorem Outlier.unique (m:c∈l) (e:c.z=a.z) : c=a:=by
  have inj (t:Net) (nd:(labels t).Nodup) (u:c∈t) (v:a∈t) : c=a:=by
    induction t with
    | nil=>exact (List.not_mem_nil u).elim
    | cons b t ih=>
      obtain ⟨fresh,rest⟩:=List.nodup_cons.mp (show (b.z::labels t).Nodup from nd)
      rcases List.mem_cons.mp u with ha|u'
      · subst b
        rcases List.mem_cons.mp v with h|v'
        · exact h.symm
        exact (fresh (e.symm ▸ List.mem_map_of_mem v')).elim
      rcases List.mem_cons.mp v with hb|v'
      · subst b;exact (fresh (e ▸ List.mem_map_of_mem u')).elim
      exact ih rest u' v'
  exact inj _ (List.nodup_cons.mp o.distinct).2 m o.mem

structure Up (a:Cell):Prop where
  x:a.x∈pool
  y:a.y∈pool
  p:0<a.p
  r:a.r=0
  cases:(a.op=.plus ∧ a.z=2^a.p*a.x+a.y) ∨ (a.op=.minusR ∧ a.z=2^a.p*a.x-a.y)

theorem Outlier.up : Up a:=by
  obtain ⟨⟨mode,_,_,eq⟩,x,y,_,nx,ny⟩:=inputs o.ok o.distinct o.mem
  have xx:=o.inPool x (Ne.symm nx)
  have yy:=o.inPool y (Ne.symm ny)
  obtain ⟨_,_,lx,_⟩:=small xx
  obtain ⟨_,_,ly,_⟩:=small yy
  have px:=(small xx).1
  have py:=(small yy).1
  have big:=o.high
  rcases mode with ⟨p,r⟩|⟨p,r⟩
  · rw [r,Int.pow_zero,Int.one_mul] at eq
    refine ⟨xx,yy,p,r,?_⟩
    cases op:a.op
    · exact .inl ⟨rfl,by rw [op,Op.apply] at eq;exact eq.symm⟩
    · exact .inr ⟨rfl,by rw [op,Op.apply] at eq;exact eq.symm⟩
    have:=Int.mul_pos (pos a.p) (show 0<a.x by omega)
    rw [op,Op.apply] at eq
    omega
  have ge:=Int.mul_le_mul_of_nonneg_right (WordBits.up (show 1≤a.r by omega)) (show 0≤a.z by omega)
  rw [p,Int.pow_zero,Int.one_mul] at eq
  cases op:a.op <;>rw [op,Op.apply] at eq <;>omega

end LP.Wide
