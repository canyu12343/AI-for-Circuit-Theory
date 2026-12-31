import SevenGraphKinds
namespace Safe.Seven.Graph
open Gap Safe.Dual
variable {T L l s : List Int} {r:Int→Nat} {M J H a b c d B C x y z u v : Int}

open Safe.Dyad
variable {p q s w:Nat} {η:Int}

theorem link_root (oa:IsOdd a) (ob:IsOdd b) (oc:IsOdd c) (od:IsOdd d)
    (left:H=2^p*a+u) (right:H=2^q*c+v) (su:Signed u b) (sv:Signed v d)
    (pb:0<b) (pd:0<d) (single:Safe.Seven.Single (u-v)) : Gate a c 1 ∧ Gate b d 1 := by
  obtain ⟨k,eq⟩:=single
  refine ⟨Tri.gate (p:=p) (q:=q) (r:=k) oa oc one_odd ?_,
    Tri.gate (p:=0) (q:=0) (r:=k) ob od one_odd ?_⟩
  · unfold Tri;rw [Int.mul_one];omega
  have :=positive k
  unfold Tri Signed at *
  simp only [Int.pow_zero,Int.one_mul,Int.mul_one]
  omega

theorem Frame.later (f:Frame M J H T L r) (first:Fired L r H a b x)
    (last:Fired L r H c d y) (na:a≠H) (nb:b≠H) (ty:Active L r H y) (lt:r x<r y)
    (ac:Gate a c 1) (bd:Gate b d 1) : False := by
  obtain ⟨hx,ax,bx⟩:=first.times
  have ly:r H<r y:=Nat.lt_of_le_of_lt hx lt
  have py:r 1<r y:=by rw [f.first];omega
  have root: (1:Int)≠H := Int.ne_of_lt f.high
  rcases last.away (fun e=>by rw [e] at ly;omega) with ⟨e,_,_⟩|⟨e,_,_⟩
  · exact f.block ty ly f.root first.1 root na py (by omega) (e.symm ▸ gate_pivot ac)
  exact f.block ty ly f.root first.2.1 root nb py (by omega) (e.symm ▸ gate_pivot bd)

theorem Frame.bypass (f:Frame M J H T L r) (first:Fired L r H a b x)
    (last:Fired L r H c d y) (na:a≠H) (nb:b≠H) (nc:c≠H) (nd:d≠H)
    (tx:Active L r H x) (ty:Active L r H y) (ne:x≠y)
    (links:Gate a c 1 ∧ Gate b d 1) : False := by
  have mem {u:Int} (t:Active L r H u) : u∈L :=
    t.elim (fun e=>e.symm ▸ f.hit) (fun m=>m.1)
  rcases Nat.lt_trichotomy (r x) (r y) with lt|eq|gt
  · exact f.later first last na nb ty lt links.1 links.2
  · exact ne (f.inj _ (mem tx) _ (mem ty) eq)
  exact f.later last first nc nd tx gt links.1.swap links.2.swap

theorem Frame.first_diff (f:Frame M J H T L r) (e:Ends L r H J a B C d x y z)
    (t:Stage w M J H a B C d b c η p q s) (sg:Safe.Seven.Single (b-c)) : False := by
  have pair:=link_root t.sa.2.2 t.sb.2.2 t.oj t.sc.2.2 t.eq1 t.eq2 t.sb' t.sc' t.sb.1 t.sc.1 sg
  exact f.bypass e.ax e.cy (f.notH (f.anchor e.ax.1 t.sa))
    (f.notH (f.anchor e.ax.2.1 t.sb)) (Int.ne_of_lt f.above)
    (f.notH (f.anchor e.cy.2.1 t.sc)) e.activeX e.activeY e.xy pair

theorem Frame.second_diff (f:Frame M J H T L r) (e:Ends L r H J a B C d x y z)
    (t:Stage w M J H a B C d b c η p q s) (sg:Safe.Seven.Single (b+η*J)) : False := by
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

#print axioms Frame.first_diff
#print axioms Frame.second_diff
end Safe.Seven.Graph
