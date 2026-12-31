import BiSum
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}


def Feasible26 (l:Net) : Prop :=
  Solves l filter15 ∧ (1::labels l).Nodup ∧ l.length≤26

def Used (l:Net) : Prop := ∀a∈l,a.z∉filter15→useful l a.z

theorem bounded (ok:Legal l) (n:(1::labels l).Nodup)
    (small:∀c∈l,c.z<2048) : Fits l 11:=by
  have ext {x:Int} (m:x∈1::labels l) : 1≤x ∧ x<2048:=by
    rcases List.mem_cons.mp m with rfl|m
    · decide
    obtain ⟨c,d,rfl⟩:=List.mem_map.mp m
    exact ⟨(inputs ok n d).1.2.1,small _ d⟩
  have powers {j:Nat} {z:Int} (posz:1≤z) (lt:2^j*z<4096) : j≤11:=by
    by_cases a:j≤11
    · exact a
    have:=WordBits.up (show 12≤j by omega)
    have:=Int.mul_le_mul_of_nonneg_left posz (Int.le_of_lt (pos j))
    omega
  intro c m
  obtain ⟨⟨a,_,_,eq⟩,x,y,z,_⟩:=inputs ok n m
  have gx:=ext x
  have gy:=ext y
  have gz:=ext (List.mem_cons_of_mem _ z)
  have tmp:2^c.p*c.x<4096 ∧ 2^c.r*c.z<4096:=by
    rcases a with ⟨_,r⟩|⟨p,_⟩
    · rw [r,Int.pow_zero,Int.one_mul] at eq ⊢
      cases op:c.op <;>rw [op,Op.apply] at eq <;>omega
    rw [p,Int.pow_zero,Int.one_mul] at eq ⊢
    cases op:c.op <;>rw [op,Op.apply] at eq <;>omega
  exact ⟨gz.2,powers gx.1 tmp.1,powers gz.1 tmp.2,tmp⟩

theorem Feasible26.split (s:Feasible26 l) : Fits l 11 ∨ ∃a:Cell,Outlier l a:=by
  by_cases ex:∃a∈l,2048≤a.z
  · obtain ⟨a,m,h⟩:=ex
    have nd:(1::a.z::filter15).Nodup:=(List.Perm.swap _ _ _).nodup
      (List.nodup_cons.mpr (show a.z∉pool ∧ pool.Nodup from ⟨no_high h,labels25⟩))
    have all:Solves l (a.z::filter15):=by
      refine ⟨s.1.1,?_⟩
      intro x p
      rcases List.mem_cons.mp p with rfl|p
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem m)
      exact s.1.2 p
    exact .inr ⟨a,s.1.1,m,h,exact_labels all nd s.2.2⟩
  exact .inl (bounded s.1.1 s.2.1 (fun c m=>Int.lt_of_not_ge fun e=>ex ⟨c,m,e⟩))

theorem Feasible26.size (s:Feasible26 l) : l.length=25 ∨ l.length=26:=by
  have:=s.2.2
  by_cases small:l.length≤25
  · have h:=(exact_labels s.1 labels25 small).length_eq
    rw [labels,List.length_map] at h
    exact .inl h
  omega

theorem only25 (s:Feasible26 l) (len:l.length=25) (r:Rates b f l) :
    25*b+59≤total f l:=by
  have p:=exact_labels s.1 labels25 (Nat.le_of_eq len)
  have all:=p.cons 1
  have lower (c:Cell) (m:c∈l) : b+q25 c.z+contributions cuts25 c≤f c:=by
    obtain ⟨ok,x,y,z,nx,ny⟩:=inputs s.1.1 s.2.1 m
    have g:=old_price ok (all.subset x) (all.subset y) (p.subset z) nx ny
    have:=r.inPool c m (all.subset x) (all.subset y) (p.subset z) g.1
    omega
  have hs:=all_cuts cuts25 s.1.1 p.symm.subset active25
  have main:=add_labels _ _ lower
  rw [prices_perm q25 p,len] at main
  have:=lower25
  omega

theorem used26 : Used lp26:=by
  intro a m nz
  have test:∀c∈lp26,c.z∈filter15 ∨ c.z=3:=by decide +kernel
  have e:=(test _ m).resolve_left nz
  exact ⟨⟨3,199,6,0,.minusL,7⟩,by decide +kernel,.inl e.symm⟩

end LP.Wide
