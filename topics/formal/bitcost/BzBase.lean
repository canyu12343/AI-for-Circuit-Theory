import ByPerm
import BxShift

/- A directed cut certificate for exact costs of minimum-length networks.
   Positive odd labels, normalized shifts, both subtraction directions.
   Each mandatory label is charged a signed amount. A set of mandatory
   labels is charged a nonnegative weight at its first entrance. -/
namespace WordBits.Lowpass
set_option maxHeartbeats 1800000

variable {l:Net} {T S U:List Int} {c:Cell} {f:Cell→Int} {B:Int}

abbrev Cut := List Int × Nat

def crosses (u:Cut) (c:Cell) : Int :=
  if c.z∈u.1 ∧ c.x∉u.1 ∧ c.y∉u.1 then u.2 else 0

def contributions (us:List Cut) (c:Cell) : Int :=
  (us.map (fun u=>crosses u c)).sum

def demand (us:List Cut) : Int := (us.map (fun u=>(u.2:Int))).sum

def active (T:List Int) (u:Cut) : Bool :=
  decide (1∉u.1) && u.1.any (fun z=>decide (z∈T))

theorem crosses_nonneg (u:Cut) (c:Cell) : 0≤crosses u c:=by
  unfold crosses
  split <;> omega

theorem crosses_sum (u:Cut) (l:Net) : 0≤total (crosses u) l:=by
  induction l with
  | nil=>exact Int.le_refl _
  | cons c t ih=>rw [total_cons]; exact Int.add_nonneg (crosses_nonneg _ _) ih

theorem enter (u:Cut) (cl:Legal l) (root:1∉u.1)
    (hit:∃z∈labels l,z∈u.1) : (u.2:Int)≤total (crosses u) l:=by
  induction cl with
  | base=>obtain ⟨_,h,_⟩:=hit; exact (List.not_mem_nil h).elim
  | @step c t _ hx hy _ ih=>
    rw [total_cons]
    by_cases e:∃z∈labels t,z∈u.1
    · have:=ih e; have:=crosses_nonneg u c; omega
    have out:c.z∈u.1:=by
      obtain ⟨z,h,m⟩:=hit
      rcases List.mem_cons.mp h with a|b
      · exact a ▸ m
      exact (e ⟨z,b,m⟩).elim
    have old {x:Int} (h:x∈1::labels t) : x∉u.1:=by
      rcases List.mem_cons.mp h with rfl|m
      · exact root
      exact fun a=>e ⟨_,m,a⟩
    rw [crosses,ite_eq_left ⟨out,old hx,old hy⟩]
    have:=crosses_sum u t
    omega

theorem split_cut (u:Cut) (us:List Cut) (l:Net) :
    total (contributions (u::us)) l=total (crosses u) l+total (contributions us) l:=by
  induction l with
  | nil=>rfl
  | cons c t ih=>
    have e:contributions (u::us) c=crosses u c+contributions us c:=by
      simp only [contributions,List.map_cons,List.sum_cons]
    rw [total_cons,total_cons,total_cons,ih,e]
    omega

theorem all_cuts (us:List Cut) (cl:Legal l) (sub:T⊆labels l)
    (h:us.all (active T)=true) : demand us≤total (contributions us) l:=by
  induction us with
  | nil=>
    have e:total (contributions []) l=0:=by
      clear cl sub
      induction l with
      | nil=>rfl
      | cons c t ih=>rw [total_cons,ih]; rfl
    rw [e]
    exact Int.le_refl _
  | cons u us ih=>
    rw [List.all_cons] at h
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
    have root:1∉u.1:=of_decide_eq_true (Bool.and_eq_true_iff.mp a).1
    obtain ⟨z,m,t⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp a).2
    have d:=enter u cl root ⟨z,sub (of_decide_eq_true t),m⟩
    have g:=ih b
    have e:demand (u::us)=(u.2:Int)+demand us:=by simp [demand]
    rw [e,split_cut]
    omega

theorem add_labels (q:Int→Int) (us:List Cut)
    (loc:∀c∈l,B+q c.z+contributions us c≤f c) :
    (l.length:Int)*B+((labels l).map q).sum+total (contributions us) l≤total f l:=by
  induction l with
  | nil=>simp [total,labels]
  | cons c t ih=>
    have a:=loc c List.mem_cons_self
    have b:=ih (fun j m=>loc j (List.mem_cons_of_mem _ m))
    rw [show labels (c::t)=c.z::labels t by rfl,List.map_cons,List.sum_cons,
        List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,total_cons,total_cons]
    omega

theorem prices_perm (q:Int→Int) (p:S.Perm U) : (S.map q).sum=(U.map q).sum:=by
  induction p with
  | nil=>rfl
  | cons _ _ ih=>simp only [List.map_cons,List.sum_cons,ih]
  | swap=>simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ a b=>exact a.trans b

theorem exact_labels (ok:Solves l T) (nd:(1::T).Nodup) (len:l.length≤T.length) :
    (labels l).Perm T:=by
  obtain ⟨away,t⟩:=List.nodup_cons.mp nd
  apply ByCase.exact_cover t _ (by simpa [labels] using len)
  intro x hx
  exact (List.mem_cons.mp (ok.2 hx)).resolve_left (fun e=>away (e ▸ hx))

theorem inputs (cl:Legal l) (nd:(1::labels l).Nodup) (mem:c∈l) :
    c.ok ∧ c.x∈1::labels l ∧ c.y∈1::labels l ∧ c.z∈labels l ∧ c.z≠c.x ∧ c.z≠c.y:=by
  induction cl with
  | base=>exact (List.not_mem_nil mem).elim
  | @step d t _ hx hy valid ih=>
    have h:(1::d.z::labels t).Nodup:=nd
    have k:=(List.Perm.swap _ _ _).nodup h
    obtain ⟨fresh,rem⟩:=List.nodup_cons.mp k
    have lift {x:Int} (m:x∈1::labels t) : x∈1::labels (d::t):=by
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨valid,lift hx,lift hy,List.mem_cons_self,
        fun e=>fresh (e.symm ▸ hx),fun e=>fresh (e.symm ▸ hy)⟩
    obtain ⟨good,a,b,z,nx,ny⟩:=ih rem m
    exact ⟨good,lift a,lift b,List.mem_cons_of_mem _ z,nx,ny⟩

theorem certificate (q:Int→Int) (us:List Cut) (ok:Solves l T)
    (nd:(1::T).Nodup) (len:l.length≤T.length) (ac:us.all (active T)=true)
    (loc:∀c:Cell,c.ok→c.x∈1::T→c.y∈1::T→c.z∈T→c.z≠c.x→c.z≠c.y→
      B+q c.z+contributions us c≤f c) :
    l.length=T.length ∧ (T.length:Int)*B+(T.map q).sum+demand us≤total f l:=by
  have pe:=exact_labels ok nd len
  have h:l.length=T.length:=by simpa [labels] using pe.length_eq
  have all:=pe.cons 1
  have charges:=all_cuts us ok.1 pe.symm.subset ac
  have bill:=add_labels (l:=l) (f:=f) (B:=B) q us (by
    intro c m
    obtain ⟨v,x,y,z,nx,ny⟩:=inputs ok.1 (all.symm.nodup nd) m
    exact loc c v (all.subset x) (all.subset y) (pe.subset z) nx ny)
  rw [prices_perm q pe,h] at bill
  exact ⟨h,by omega⟩

#print axioms certificate
end WordBits.Lowpass
