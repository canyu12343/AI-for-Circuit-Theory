import PeakData
import SevenGraphBound
/- Reuse the chronological argument; only the threshold in the arithmetic
   interface changes. The final statement uses an inclusive numerical cap. -/
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}
variable {w:Nat}
theorem Frame.peak_split (f:Frame M J H T L r) (hw:14≤w) (base:M=2^w)
    (high:Safe.Peak.limit w<H) (three:Three M J H) :
    (∃a b, Small M a ∧ Small M b ∧ Table M J H a b a b) ∨
    ∃a B C d b c η p k s,Safe.Peak.Stage w M J H a B C d b c η p k s ∧ Table M J H a B C d := by
  have sq:=Safe.Peak.square hw base high
  by_cases both:Both M J H
  · exact .inl (f.both_table base sq three both)
  obtain ⟨a,B,C,d,sa,sb,sc,sd,⟨p,hp,b,eb,e1⟩,⟨k,hk,c,ec,e2⟩,mix,tab⟩:=
    f.ordinary base sq three both
  have last : ∃η:Int,∃s:Nat, (η=1 ∨ η= -1) ∧ 1≤s ∧ H+η*J=2^s*d := by
    rcases mix with ⟨s,hs,e⟩|⟨s,hs,e⟩
    · exact ⟨1,s,.inl rfl,hs,by simpa using e⟩
    exact ⟨-1,s,.inr rfl,hs,by rw [Int.neg_mul,Int.one_mul];omega⟩
  obtain ⟨η,s,sign,hs,e3⟩:=last
  exact .inr ⟨a,B,C,d,b,c,η,p,k,s,⟨hw,base,high,f.middle,f.above,f.near.2.2,f.odd,
    sa,sb,sc,sd,hp,hk,hs,eb,ec,sign,e1,e2,e3⟩,tab⟩


section
variable {p q s:Nat} {η:Int}
theorem Frame.peak_first_diff (f:Frame M J H T L r) (e:Ends L r H J a B C d x y z)
    (t:Safe.Peak.Stage w M J H a B C d b c η p q s) (sg:Safe.Seven.Single (b-c)) : False := by
  have pair:=link_root t.sa.2.2 t.sb.2.2 t.oj t.sc.2.2 t.eq1 t.eq2 t.sb' t.sc' t.sb.1 t.sc.1 sg
  exact f.bypass e.ax e.cy (f.notH (f.anchor e.ax.1 t.sa))
    (f.notH (f.anchor e.ax.2.1 t.sb)) (Int.ne_of_lt f.above)
    (f.notH (f.anchor e.cy.2.1 t.sc)) e.activeX e.activeY e.xy pair

theorem Frame.peak_second_diff (f:Frame M J H T L r) (e:Ends L r H J a B C d x y z)
    (t:Safe.Peak.Stage w M J H a B C d b c η p q s) (sg:Safe.Seven.Single (b+η*J)) : False := by
  have last:H=2^s*d+(-(η*J)):=by have:=t.eq3;omega
  have sv:Signed (-(η*J)) J:=by
    rcases t.sign with g|g
    · exact .inr (by rw [g,Int.one_mul])
    exact .inl (by rw [g,Int.neg_mul,Int.one_mul,Int.neg_neg])
  have s0:Safe.Seven.Single (b-(-(η*J))):=by rwa [Int.sub_neg]
  have pair:=link_root t.sa.2.2 t.sb.2.2 t.sd.2.2 t.oj t.eq1 last t.sb' sv t.sb.1 f.near.1 s0
  exact f.bypass e.ax e.dz.flip (f.notH (f.anchor e.ax.1 t.sa))
    (f.notH (f.anchor e.ax.2.1 t.sb)) (f.notH (f.anchor e.dz.2.1 t.sd))
    (Int.ne_of_lt f.above) e.activeX e.activeZ e.xz pair


end
theorem Frame.peak_solve (f:Frame M J H T L r) (hw:14≤w) (base:M=2^w)
    (high:Safe.Peak.limit w<H) (classify:Safe.Peak.Classification)
    (one:Must L r H u) : Solved T H := by
  by_cases shared:Shared L r H
  · rcases f.peak_split hw base high (f.three shared) with
        ⟨a,b,_,_,tab⟩|⟨a,B,C,d,b,c,η,p,k,t,h,tab⟩
    · obtain ⟨_,_,_,e⟩:=f.ends shared tab
      exact e.impossible.elim
    obtain ⟨x,y,z,e⟩:=f.ends shared tab
    have ma:=f.anchor e.ax.1 h.sa
    have mb:=f.anchor e.ax.2.1 h.sb
    have mc:=f.anchor e.cy.2.1 h.sc
    have md:=f.anchor e.dz.2.1 h.sd
    rcases classify h with bc|bj|⟨g1,g2,g3⟩|repair
    · exact (f.peak_first_diff e h bc).elim
    · exact (f.peak_second_diff e h bj).elim
    · exact (f.alias e ma mb g1 g2 g3).elim
    obtain ⟨basis,forced,layout,plan⟩:=f.layout e ma mb mc md
    exact f.restore plan (repair T f.target f.origin ma mb mc md basis forced _ _ layout plan.history)
  exact single f one (fun z mz=>Classical.byContradiction (fun ne=>shared ⟨z,u,mz,one,ne⟩))


end Safe.Seven.Graph

namespace Safe.Peak.Graph
open Gap Safe.Dual Safe.Seven.Graph
variable {T l : List Int} {H:Int} {w:Nat}
theorem reduce_clean (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (high:Safe.Peak.limit w<H) (classify:Safe.Peak.Classification) (c:Circuit l) (clean:Clean l)
    (out:Outputs T l) (budget:l.length≤T.length+2) (hit:H∈l) (bound:∀x∈l,x≤H) :
    Answer T l.length H := by
  obtain ⟨r,ord,_⟩:=schedule c clean
  have big:(8:Int)≤2^w:=up (by omega:3≤w)
  have sq := Safe.Peak.square hw (M:=2^w) rfl high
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
    obtain ⟨u,v,su,sv,reach⟩:=f.peak_solve hw rfl high classify m
    obtain ⟨s,cs,os,ls,low⟩:=pack (fun _ k=>f.small k) su sv reach
    exact ⟨s,cs,os,by omega,low⟩
  exact none_needed o out (fun x mx=>by have:=fit x mx;omega) (fun x h=>has ⟨x,h⟩)

theorem reduce (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (high:Safe.Peak.limit w<H) (classify:Safe.Peak.Classification) (c:Circuit l)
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

theorem limited (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (classify:Safe.Peak.Classification) (m:Nat) (c:Circuit l)
    (out:Outputs T l) (budget:l.length≤T.length+2) (lim:∀x∈l,x≤m) :
    ∃s,Circuit s ∧ Outputs T s ∧ (∀x∈s,x≤limit w) ∧ s.length≤l.length := by
  induction m generalizing l with
  | zero =>
    have :=mid_limit hw
    have :=positive (3*w-8)
    exact ⟨l,c,out,fun x mx=>by have:=lim _ mx;omega,Nat.le_refl _⟩
  | succ m ih =>
    by_cases high:limit w<↑(m+1)
    · obtain ⟨s,cs,os,ls,low⟩:=reduce hw nd no1 fit high classify c out budget lim
      obtain ⟨p,cp,op,fp,len⟩:=ih cs os (by omega) (fun x mx=>by have:=low x mx;omega)
      exact ⟨p,cp,op,fp,by omega⟩
    exact ⟨l,c,out,fun x mx=>by have:=lim _ mx;omega,Nat.le_refl _⟩

theorem bound (w n:Nat) (T:List Int) (hw:14≤w) (nd:T.Nodup) (no1:1∉T)
    (fit:Fits w T) (budget:n≤T.length+2) (classify:Safe.Peak.Classification) :
    (∃l,Circuit l ∧ Outputs T l ∧ (∀x∈l,x≤limit w) ∧ l.length≤n) ↔
      ∃l,Circuit l ∧ Outputs T l ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,out,_,len⟩;exact ⟨l,c,out,len⟩
  rintro ⟨l,c,out,len⟩
  obtain ⟨m,b⟩:=ceiling l
  obtain ⟨s,cs,os,fs,ls⟩:=limited hw nd no1 fit classify m c out (by omega) b
  exact ⟨s,cs,os,fs,by omega⟩


#print axioms bound
end Safe.Peak.Graph
