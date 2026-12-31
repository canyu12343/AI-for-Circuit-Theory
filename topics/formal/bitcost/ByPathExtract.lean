import ByPathStep
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

def Gap (b i j q:Nat) : Prop := i=j+b*q ∨ j=i+b*q

theorem gap_succ (step:i=j+b ∨ j=i+b) (g:Gap b j m q) :
    ∃r,r≤q+1 ∧ Gap b i m r:=by
  cases q with
  | zero=>
    simp only [Gap,Nat.mul_zero,Nat.add_zero] at g
    exact ⟨1,by omega,by rw [Gap,Nat.mul_one];omega⟩
  | succ q=>
    rw [Gap,Nat.mul_succ] at g
    rcases step with u|u <;> rcases g with v|v
    · exact ⟨q+1+1,by omega,by simp only [Gap,Nat.mul_succ];omega⟩
    · exact ⟨q,by omega,by unfold Gap;omega⟩
    · exact ⟨q,by omega,by unfold Gap;omega⟩
    exact ⟨q+1+1,by omega,by simp only [Gap,Nat.mul_succ];omega⟩

def Walk (b i:Nat) (s:Int→Nat) (c:Cell) : Prop :=
  1≤s c.z ∧ ∃q,q+s c.z≤s (M i) ∧ Gap b i (span c.z) q

theorem walk_here (hi:2≤i) (out:c.z=M i) (lv:1≤s c.z) : Walk b i s c:=by
  exact ⟨lv,0,by rw [out];omega,by simp [Gap,out,span_M hi]⟩

theorem walk_step (step:i=j+b ∨ j=i+b) (dep:s (M j)+1≤s (M i))
    (p:Walk b j s c) : Walk b i s c:=by
  obtain ⟨lo,q,h,g⟩:=p
  obtain ⟨r,le,rel⟩:=gap_succ step g
  exact ⟨lo,r,by omega,rel⟩

theorem extract (cl:Clean a n w (M b) l) (hb:2≤b) (eb:b%2=0) (low:b<a)
    (lv:Levels l s D) (hi:InBand a i) (mem:M i∈labels l) :
    ∃t:Net,t.Sublist l ∧ (i:Int)≤total (More n b) t ∧ ∀c∈t,Walk b i s c:=by
  induction l generalizing i with
  | nil=>exact (List.not_mem_nil mem).elim
  | cons c l ih=>
    have old:Levels l s D:=fun d m=>lv d (List.mem_cons_of_mem _ m)
    rcases List.mem_cons.mp mem with z|mem
    · change M i=c.z at z
      have dep:=(lv c List.mem_cons_self).1
      have:=hi.1;have:=cl.high
      have here:Walk b i s c:=walk_here (by omega) z.symm (by omega)
      rcases move cl hb eb low hi z.symm dep with r|⟨j,hj,m,d,f,p⟩
      · exact ⟨[c],List.Sublist.cons_cons _ (List.nil_sublist _),by simpa [total] using r,
          fun _ hc=>(List.mem_singleton.mp hc).symm ▸ here⟩
      obtain ⟨t,st,pay,rules⟩:=ih cl.tail old hj m
      refine ⟨c::t,st.cons_cons _,by rw [total_cons];omega,?_⟩
      intro v mv
      rcases List.mem_cons.mp mv with rfl|m
      · exact here
      exact walk_step f d (rules v m)
    obtain ⟨t,st,p,r⟩:=ih cl.tail old hi mem
    exact ⟨t,st.cons _,p,r⟩

def Zone (b D i:Nat) (c:Cell) : Prop := ∃q,q<D ∧ Gap b i (span c.z) q

theorem route_set (cl:Clean a n w (M b) l) (hb:2≤b) (eb:b%2=0) (low:b<a)
    (lv:Levels l s D) (hi:InBand a i) (mem:M i∈labels l) :
    ∃t:Net,t⊆l ∧ t.Nodup ∧ (i:Int)≤total (More n b) t ∧ ∀c∈t,Zone b D i c:=by
  obtain ⟨t,st,p,r⟩:=extract cl hb eb low lv hi mem
  have h:s (M i)≤D:=by
    obtain ⟨d,md,e⟩:=List.mem_map.mp mem
    rw [←e];exact (lv d md).2
  refine ⟨t,st.subset,(nd_cells (List.nodup_cons.mp cl.nd).2).sublist st,p,?_⟩
  intro d m
  obtain ⟨f,q,e,g⟩:=r d m
  exact ⟨q,by omega,g⟩

theorem sum_cat (f:Cell→Int) (l t:Net) :
    total f (l++t)=total f l+total f t:=by simp [total,List.map_append,List.sum_append]

theorem sum_pos {f:Cell→Int} (nn:∀c∈l,0≤f c) : 0≤total f l:=by
  induction l with
  | nil=>exact Int.le_refl _
  | cons c l ih=>
    rw [total_cons]
    exact Int.add_nonneg (nn c List.mem_cons_self)
      (ih (fun d m=>nn d (List.mem_cons_of_mem _ m)))

theorem sum_subset {f:Cell→Int} (nn:∀c∈l,0≤f c) (st:t⊆l) (nd:t.Nodup) :
    total f t≤total f l:=by
  induction t generalizing l with
  | nil=>exact sum_pos nn
  | cons c q ih=>
    obtain ⟨a,b,rfl⟩:=List.append_of_mem (st List.mem_cons_self)
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    have sub:a++b ⊆ a++c::b:=by
      intro v m
      rcases List.mem_append.mp m with m|m
      · exact List.mem_append.mpr (.inl m)
      exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ m))
    have incl:q⊆a++b:=by
      intro d m
      have mem:=List.perm_middle.subset (st (List.mem_cons_of_mem _ m))
      exact (List.mem_cons.mp mem).resolve_left (fun e=>fresh (e ▸ m))
    have r:=ih (fun d m=>nn d (sub m)) incl rest
    rw [sum_cat] at r
    rw [total_cons,sum_cat,total_cons]
    omega

theorem more_sum (n:Nat) (nd:(labels l).Nodup) :
    total (More n b) l=total (delta n) l+if M (2*b)∈labels l then b else 0:=by
  induction l with
  | nil=>simp [total,labels]
  | cons c l ih=>
    obtain ⟨no,old⟩:=List.nodup_cons.mp nd
    rw [total_cons,total_cons,More,ih old]
    change c.z∉labels l at no
    simp only [show labels (c::l)=c.z::labels l by rfl,List.mem_cons]
    by_cases e:c.z=M (2*b)
    · rw [e] at no
      simp [e,no];omega
    simp [e,Ne.symm e];omega

#print axioms route_set
#print axioms more_sum
end WordBits.Frontier
