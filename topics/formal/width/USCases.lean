import USCap
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

open Safe.Seven.Graph
variable {T L l : List Int} {ord : Int→Nat}
theorem splitScene (f:Graph.Frame M J H T L ord) (hw:14≤w) (base:M=2^w)
    (sq:M*M≤H) (three:Three M J H) :
    (∃a b, Small M a ∧ Small M b ∧ Table M J H a b a b) ∨
    ∃a B C d b c η p k s,Scene w M J H a B C d b c η p k s ∧ Table M J H a B C d := by
  by_cases both:Both M J H
  · exact .inl (f.both_table base sq three both)
  obtain ⟨a,B,C,d,sa,sb,sc,sd,⟨p,hp,b,eb,e1⟩,⟨k,hk,c,ec,e2⟩,mix,tab⟩:=
    f.ordinary base sq three both
  have last : ∃η:Int,∃s:Nat, (η=1 ∨ η= -1) ∧ 1≤s ∧ H+η*J=2^s*d := by
    rcases mix with ⟨s,hs,e⟩|⟨s,hs,e⟩
    · exact ⟨1,s,.inl rfl,hs,by simpa using e⟩
    exact ⟨-1,s,.inr rfl,hs,by rw [Int.neg_mul,Int.one_mul];omega⟩
  obtain ⟨η,s,sign,hs,e3⟩:=last
  exact .inr ⟨a,B,C,d,b,c,η,p,k,s,⟨hw,base,sq,f.middle,f.above,f.near.2.2,f.odd,
    sa,sb,sc,sd,hp,hk,hs,eb,ec,sign,e1,e2,e3⟩,tab⟩


theorem secondDiff (f:Graph.Frame M J H T L ord) (e:Ends L ord H J a B C d x y z)
    (t:Scene w M J H a B C d b c η p r s) (sg:Safe.Seven.Single (b+η*J)) : False := by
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


theorem solve (fr:Graph.Frame M J H T (1::l) ord)
    (hw:14≤w) (base:M=2^w) (sq:M*M≤H)
    (one:Must (1::l) ord H x) (c:Circuit l) (cl:Clean l) :
    Solved T H ∨ Capped (cost w) (·≤cost w) l := by
  by_cases shared:Shared (1::l) ord H
  · rcases splitScene fr hw base sq (fr.three shared) with
        ⟨a,b,_,_,tab⟩|⟨a,B,C,d,b,c0,η,p,k,t,h,tab⟩
    · obtain ⟨_,_,_,e⟩:=fr.ends shared tab
      exact e.impossible.elim
    obtain ⟨i,j,z,e⟩:=fr.ends shared tab
    have ma:=fr.anchor e.ax.1 h.sa
    have mb:=fr.anchor e.ax.2.1 h.sb
    have mc:=fr.anchor e.cy.2.1 h.sc
    have md:=fr.anchor e.dz.2.1 h.sd
    rcases h.classify with bj|⟨g1,g2,g3⟩|star|ok
    · exact (secondDiff fr e h bj).elim
    · exact (fr.alias e ma mb g1 g2 g3).elim
    · obtain ⟨basis,forced,layout,plan⟩:=fr.layout e ma mb mc md
      have rep : Handles M J H a B C d := star.repair fr.near fr.high
      exact .inl (fr.restore plan (rep T fr.target fr.origin ma mb mc md basis forced _ _ layout plan.history))
    exact .inr (cap_clean c cl (fun _ h=>h) (h.all_cap fr tab ok))
  exact .inl (single fr one (fun z mz=>Classical.byContradiction (fun ne=>shared ⟨z,x,mz,one,ne⟩)))

#print axioms solve
end Safe.US
