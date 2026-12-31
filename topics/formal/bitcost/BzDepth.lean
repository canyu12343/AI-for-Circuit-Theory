import BzRows
import BzWitness
namespace WordBits.Lowpass
open WordBits.ByCase
set_option maxHeartbeats 2400000
variable {T:List Int} {l:Net} {B:Int} {f:Cell→Int} {s h:Int→Nat} {D n:Nat} {v:Int}

theorem strict_labels (q:Int→Int) (us:List Cut)
    (loc:∀c∈l,B+q c.z+contributions us c≤f c)
    (one:∃c∈l,B+q c.z+contributions us c<f c) :
    (l.length:Int)*B+((labels l).map q).sum+total (contributions us) l<total f l:=by
  induction l with
  | nil=>obtain ⟨_,h,_⟩:=one;exact (List.not_mem_nil h).elim
  | cons c t ih=>
    have a:=loc c List.mem_cons_self
    have rest:∀u∈t,B+q u.z+contributions us u≤f u:=fun _ m=>loc _ (List.mem_cons_of_mem _ m)
    rw [show labels (c::t)=c.z::labels t by rfl,List.map_cons,List.sum_cons,
        List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,total_cons,total_cons]
    obtain ⟨u,m,lt⟩:=one
    rcases List.mem_cons.mp m with rfl|m
    · have:=add_labels (f:=f) (l:=t) (B:=B) q us rest
      omega
    have:=ih rest ⟨u,m,lt⟩
    omega

def TightStage (h:Int→Nat) (c:Cell) :=
  c.r=0 ∧ h c.z≤max (h c.x) (h c.y)+1

theorem propagate (cl:Legal l) (hz:h 1=0) (root:s 1=0)
    (tight:∀c∈l,TightStage h c)
    (actual:∀c∈l,max (s c.x) (s c.y)+1≤s c.z ∧ s c.z≤D) :
    ∀x∈1::labels l,h x≤s x ∧ s x≤D:=by
  induction cl with
  | base=>
    intro x m
    have e:x=1:=List.mem_singleton.mp m
    simp [e,hz,root]
  | @step c t _ x y _ ih=>
    have prev:=ih (fun _ m=>tight _ (List.mem_cons_of_mem _ m))
      (fun _ m=>actual _ (List.mem_cons_of_mem _ m))
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · simp [hz,root]
    rcases List.mem_cons.mp m with e|m
    · change z=c.z at e
      rw [e]
      have:=prev _ x
      have:=prev _ y
      have:=(tight _ List.mem_cons_self).2
      have:=actual _ List.mem_cons_self
      omega
    exact prev z (List.mem_cons_of_mem _ m)

def Result (T:List Int) (v:Int) (l:Net) (f:Cell→Int) (target:Int) (D:Nat) :=
  l.length=T.length ∧ target≤total f l ∧ v∈T ∧
   (total f l=target→(∀c∈l,c.r=0) ∧ ∀d,Staged l d→D≤d)

theorem lower (q:Int→Int) (us:List Cut)
    (ok:Solves l T) (nd:(1::T).Nodup) (len:l.length≤T.length)
    (ac:us.all (active T)=true) (rdy:(1::T).all ready=true)
    (loc:Exhaust (1::T) (strengthened q us h))
    (hn:5≤n) (cost:AddRight n B f) (hit:v∈T) (zero:h 1=0) :
    Result T v l f ((T.length:Int)*B+((T.map q).sum+demand us)) (h v):=by
  have pe:=exact_labels ok nd len
  have small:l.length=T.length:=by simpa [labels] using pe.length_eq
  have all:=pe.cons 1
  have elem:∀c∈l,B+q c.z+contributions us c≤f c ∧
      (B+q c.z+contributions us c<f c ∨ TightStage h c):=by
    intro c m
    obtain ⟨g,x,y,z,nx,ny⟩:=inputs ok.1 (all.symm.nodup nd) m
    have px:=all.subset x
    have py:=all.subset y
    have pz:c.z∈1::T:=List.mem_cons_of_mem _ (pe.subset z)
    have nr:c.z≠1:=fun e=>(List.nodup_cons.mp nd).1 (e ▸ pe.subset z)
    have gate:=loc.covers c g px py pz nr nx ny
    simp only [strengthened,bound,Bool.and_eq_true,decide_eq_true_eq] at gate
    obtain ⟨⟨sf,b⟩,or⟩:=gate
    have r:=List.all_eq_true.mp rdy
    have price:=cost.1 c
    rw [tariff,delta_exact hn (r _ px) (r _ py) (r _ pz) sf] at price
    refine ⟨by omega,?_⟩
    rcases or with u|u
    · exact .inl (by omega)
    exact .inr u
  have lc:∀c∈l,B+q c.z+contributions us c≤f c:=fun c m=>(elem c m).1
  have cuts:=all_cuts us ok.1 pe.symm.subset ac
  have val:=add_labels q us lc
  rw [prices_perm q pe,small] at val
  refine ⟨small,by omega,hit,?_⟩
  intro eq
  have good:∀c∈l,TightStage h c:=by
    intro c m
    rcases (elem c m).2 with t|t
    · have lt:=strict_labels q us lc ⟨c,m,t⟩
      rw [prices_perm q pe,small] at lt
      omega
    exact t
  refine ⟨fun c m=>(good c m).1,?_⟩
  rintro d ⟨s,b,layers⟩
  have p:=propagate ok.1 zero b good layers _ (ok.2 hit)
  omega

#print axioms lower
end WordBits.Lowpass
