import SevenGraphLayout
import MCShift
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

variable {w n:Nat}

/-- The arithmetic certificate is the only remaining input to the graph argument. -/
theorem Frame.solve (f:Frame M J H T L r) (hw:9≤w) (base:M=2^w)
    (high:2^(3*w-7)≤H) (classify:Safe.Seven.Classification)
    (one:Must L r H u) : Solved T H := by
  by_cases shared:Shared L r H
  · rcases f.split hw base high (f.three shared) with
        ⟨a,b,_,_,tab⟩|⟨a,B,C,d,b,c,η,p,k,t,h,tab⟩
    · obtain ⟨_,_,_,e⟩:=f.ends shared tab
      exact e.impossible.elim
    obtain ⟨x,y,z,e⟩:=f.ends shared tab
    have ma:=f.anchor e.ax.1 h.sa
    have mb:=f.anchor e.ax.2.1 h.sb
    have mc:=f.anchor e.cy.2.1 h.sc
    have md:=f.anchor e.dz.2.1 h.sd
    rcases classify h with bc|bj|⟨g1,g2,g3⟩|repair
    · exact (f.first_diff e h bc).elim
    · exact (f.second_diff e h bj).elim
    · exact (f.alias e ma mb g1 g2 g3).elim
    obtain ⟨basis,forced,layout,plan⟩:=f.layout e ma mb mc md
    exact f.restore plan (repair T f.target f.origin ma mb mc md basis forced _ _ layout plan.history)
  exact single f one (fun z mz=>Classical.byContradiction (fun ne=>shared ⟨z,u,mz,one,ne⟩))

theorem reduce_clean (hw:9≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (high:2^(3*w-7)≤H) (classify:Safe.Seven.Classification) (c:Circuit l) (clean:Clean l)
    (out:Outputs T l) (budget:l.length≤T.length+2) (hit:H∈l) (bound:∀x∈l,x≤H) :
    Answer T l.length H := by
  obtain ⟨r,ord,_⟩:=schedule c clean
  have big:(8:Int)≤2^w:=up (by omega:3≤w)
  have sq := square hw (M:=2^w) rfl high
  have := large_sq big
  have o:Top (1::l) r H:= by
    refine ⟨ord,List.mem_cons_of_mem _ hit,by omega,(c.good _ hit).2,?_⟩
    intro x mx nx
    rcases List.mem_cons.mp mx with e|m
    · subst x;exact ⟨by decide,by omega,one_odd⟩
    have := bound _ m
    exact ⟨(c.good _ m).1,by omega,(c.good _ m).2⟩
  by_cases has:∃y,Must (1::l) r H y
  · obtain ⟨_,m⟩:=has
    obtain ⟨J,f,ge⟩:=frame o rfl big sq m nd no1 fit out budget
    obtain ⟨u,v,su,sv,reach⟩:=f.solve hw rfl high classify m
    obtain ⟨s,cs,os,ls,low⟩:=pack (fun _ k=>f.small k) su sv reach
    exact ⟨s,cs,os,by omega,low⟩
  exact none_needed o out (fun x mx=>by have:=fit x mx;omega) (fun x h=>has ⟨x,h⟩)

theorem reduce (hw:9≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (high:2^(3*w-7)≤H) (classify:Safe.Seven.Classification) (c:Circuit l)
    (out:Outputs T l) (budget:l.length≤T.length+2) (bound:∀x∈l,x≤H) :
    Answer T l.length H := by
  obtain ⟨p,cp,clean,sub,len,all⟩:=prune c
  have op:Outputs T p:=by
    intro x hx
    rcases List.mem_cons.mp (out x hx) with e|m
    · rw [e];exact List.mem_cons_self
    exact all _ m
  by_cases hit:H∈p
  · obtain ⟨s,cs,os,ls,low⟩:=reduce_clean hw nd no1 fit high classify cp clean op
      (by omega) hit (fun x mx=>bound _ (sub mx))
    exact ⟨s,cs,os,by omega,low⟩
  refine ⟨p,cp,op,len,?_⟩
  intro x hx
  have :=bound _ (sub hx)
  have ne:x≠H:=fun e=>hit (e ▸ hx)
  omega

theorem limited (hw:9≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (classify:Safe.Seven.Classification) (m:Nat) (c:Circuit l)
    (out:Outputs T l) (budget:l.length≤T.length+2) (limit:∀x∈l,x≤m) :
    Feasible T (3*w-7) l.length := by
  induction m generalizing l with
  | zero =>
    have :=positive (3*w-7)
    exact ⟨l,c,out,fun x mx=>by have:=limit _ mx;omega,Nat.le_refl _⟩
  | succ m ih =>
    by_cases high:(2:Int)^(3*w-7)≤↑(m+1)
    · obtain ⟨s,cs,os,ls,low⟩:=reduce hw nd no1 fit high classify c out budget limit
      obtain ⟨p,cp,op,fp,len⟩:=ih cs os (by omega) (fun x mx=>by have:=low x mx;omega)
      exact ⟨p,cp,op,fp,by omega⟩
    exact ⟨l,c,out,fun x mx=>by have:=limit _ mx;omega,Nat.le_refl _⟩

theorem bound (w n:Nat) (T:List Int) (hw:9≤w) (nd:T.Nodup) (no1:1∉T)
    (fit:Fits w T) (budget:n≤T.length+2) (classify:Safe.Seven.Classification) :
    (∃l,Circuit l ∧ Outputs T l ∧ Fits (3*w-7) l ∧ l.length≤n) ↔
      ∃l,Circuit l ∧ Outputs T l ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,out,_,len⟩;exact ⟨l,c,out,len⟩
  rintro ⟨l,c,out,len⟩
  obtain ⟨m,b⟩:=ceiling l
  obtain ⟨s,cs,os,fs,ls⟩:=limited hw nd no1 fit classify m c out (by omega) b
  exact ⟨s,cs,os,fs,by omega⟩

theorem bound_shift (w n:Nat) (T:List Int) (hw:9≤w) (nd:T.Nodup) (no1:1∉T)
    (fit:Fits w T) (budget:n≤T.length+2) (classify:Safe.Seven.Classification) :
    FeasibleWith T (3*w-7) (3*w-7) (·≤3*w-7) n ↔
      ∃l,Circuit l ∧ Outputs T l ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,out,_,len⟩;exact ⟨l,c.circuit,out,len⟩
  intro free
  obtain ⟨l,c,out,f,le⟩:=(bound w n T hw nd no1 fit budget classify).mpr free
  exact ⟨l,Dyad.cap (by omega) c f,out,f,le⟩

#print axioms Frame.solve
#print axioms bound
#print axioms bound_shift
end Safe.Seven.Graph
