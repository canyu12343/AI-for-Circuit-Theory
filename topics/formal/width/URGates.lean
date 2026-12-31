import URSpan
namespace Safe.UR
open Gap Safe.Dual Safe.Seven Safe.US
variable {w p r s u n i k j m : Nat} {M J H a B C d b c η f q g x y z : Int}

open Safe.Seven.Graph
variable {T L l : List Int} {ord : Int→Nat}

/-- Admissibility follows the scaled endpoint, so it survives reorientation. -/
def Restricted (w:Nat) (x y z:Int) :=
  Shift (admissible w x) x y z ∨ Shift (admissible w y) y x z ∨ Shift (admissible w z) z x y

theorem Restricted.gate (v:Restricted w x y z) (ne:11≤z) :
    CapGate (left w) (·≤right w) x y z := by
  rcases v with k|k|k
  · exact .inl (k.mono (fun _ h=>h.1))
  · exact .inr (.inl (k.mono (fun _ h=>h.1)))
  exact .inr (.inr (k.mono (fun _ h=>h.2 ne)))

theorem allowSmall (h:Shift (·≤2*w) x y z) (hw:14≤w) :
    Shift (admissible w x) x y z :=
  h.mono (smallOK w hw x)

theorem Restricted.swap (v:Restricted w x y z) : Restricted w y x z := by
  rcases v with k|k|k
  · exact .inr (.inl k)
  · exact .inl k
  exact .inr (.inr (exch k))

theorem Restricted.pivot (v:Restricted w x y z) : Restricted w z x y := by
  rcases v with k|k|k
  · exact .inr (.inl (exch k))
  · exact .inr (.inr (exch k))
  exact .inl k

theorem Restricted.change (v:Restricted w x y z) (h:Same a b x y) : Restricted w a b z := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact v
  exact v.swap

/-- With free fanout from 1, every odd 3..9 has a one-gate implementation
    using a left shift of at most three. -/
theorem tiny (hw:14≤w) (nz:z≠1) (pos:0<z) (odd:IsOdd z) (lt:z<11) :
    CapGate (left w) (·≤right w) 1 1 z := by
  obtain ⟨e,h⟩ := odd
  have cases : z=3 ∨ z=5 ∨ z=7 ∨ z=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact .inl ⟨1,by decide,by unfold left; omega,by decide⟩
  · exact .inl ⟨2,by decide,by unfold left; omega,by decide⟩
  · exact .inl ⟨3,by decide,by unfold left; omega,by decide⟩
  exact .inl ⟨3,by decide,by unfold left; omega,by decide⟩

theorem check_clean (hw:14≤w) (c:Circuit l) (cl:Clean l) (sub:1::l⊆L)
    (ok:∀x∈L,∀y∈L,∀z∈L,x≠z→y≠z→Gate x y z→Restricted w x y z) :
    Capped (left w) (·≤right w) l := by
  induction c with
  | root => exact .root
  | @push a b z t prev ha hb g p o ih =>
    have small : 1::t⊆L := fun _ h=>sub (through _ h)
    have na:a≠z:=fun e=>cl.fresh (e ▸ ha)
    have nb:b≠z:=fun e=>cl.fresh (e ▸ hb)
    have ne : z≠1:=fun e=>cl.fresh (e.symm ▸ List.mem_cons_self)
    by_cases big:11≤z
    · exact .push (ih cl.tail small) ha hb ((ok a (small ha) b (small hb) z (sub (by simp)) na nb g).gate big) p o
    exact .push (ih cl.tail small) List.mem_cons_self List.mem_cons_self (tiny hw ne p o (by omega)) p o

theorem tableBound (v:Scene w M J H a B C d b c η p r s)
    (tab:Table M J H a B C d) (ok:Ready w M J d p r s) (pair:Pair M J H x y) :
    Restricted w x y H := by
  obtain ⟨_,kp,kr,ks⟩:=ok
  rcases tab x y pair with left|mid|last
  · have e := v.eq1
    have eb := v.sb'
    unfold Signed at eb
    exact Restricted.change (.inl ⟨p,v.pp,smallOK _ v.hw _ _ kp,by omega⟩) left
  · have e := v.eq2
    have ec := v.sc'
    unfold Signed at ec
    exact Restricted.change (.inl ⟨r,v.pr,smallOK _ v.hw _ _ kr,by omega⟩) mid
  have e := v.eq3
  exact Restricted.change (.inr (.inl ⟨s,v.ps,ks,by rcases v.sign with h|h <;> subst η <;> omega⟩)) last

theorem allBound (v:Scene w M J H a B C d b c η p r s)
    (fr:Graph.Frame M J H T L ord)
    (tab:Table M J H a B C d) (ok:Ready w M J d p r s)
    (x:Int) (hx:x∈L) (y:Int) (hy:y∈L) (z:Int) (hz:z∈L)
    (nx:x≠z) (ny:y≠z) (g:Gate x y z) : Restricted w x y z := by
  by_cases zh:z=H
  · subst z; exact tableBound v tab ok ⟨fr.allowed hx nx,fr.allowed hy ny,g⟩
  by_cases xh:x=H
  · subst x
    have yh:y≠H := by
      intro e
      subst y
      have t := fr.low _ hz zh
      exact twice_impossible t.1 t.2.2 t.2.1 fr.odd g
    exact (tableBound v tab ok ⟨fr.allowed hy yh,fr.allowed hz zh,Safe.Dyad.gate_rot g⟩).pivot
  by_cases yh:y=H
  · subst y
    exact (tableBound v tab ok ⟨fr.allowed hx xh,fr.allowed hz zh,Safe.Dyad.gate_rot g.swap⟩).pivot.swap
  have bound (a:Int) (ha:a∈L) (na:a≠H) : 0<a ∧ a<2^(2*w) := by
    refine ⟨(fr.low _ ha na).1,?_⟩
    have k := up (show w+w≤2*w by omega)
    rw [Int.pow_add,←v.base] at k
    have h := ok.1
    have := v.mid
    rcases fr.allowed ha na with small|e
    · have:=small.2.1;omega
    omega
  have sx:=bound _ hx xh
  have sy:=bound _ hy yh
  have sz:=bound _ hz zh
  rcases g with g|g|g
  · exact .inl (allowSmall (Safe.Dyad.sc_bound sx.1 sy sz g) v.hw)
  · exact .inr (.inl (allowSmall (Safe.Dyad.sc_bound sy.1 sx sz g) v.hw))
  exact .inr (.inr (allowSmall (Safe.Dyad.sc_bound sz.1 sx sy g) v.hw))


theorem solveNew (fr:Graph.Frame M J H T (1::l) ord)
    (hw:14≤w) (base:M=2^w) (sq:M*M≤H)
    (one:Must (1::l) ord H x) (c:Circuit l) (cl:Clean l) :
    Solved T H ∨ Capped (left w) (·≤right w) l := by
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
    rcases classify h with bj|⟨g1,g2,g3⟩|rep|ok
    · exact (secondDiff fr e h bj).elim
    · exact (fr.alias e ma mb g1 g2 g3).elim
    · obtain ⟨basis,forced,layout,plan⟩:=fr.layout e ma mb mc md
      exact .inl (fr.restore plan (rep T fr.target fr.origin ma mb mc md basis forced _ _ layout plan.history))
    exact .inr (check_clean hw c cl (fun _ h=>h) (allBound h fr tab ok))
  exact .inl (single fr one (fun z mz=>Classical.byContradiction (fun ne=>shared ⟨z,x,mz,one,ne⟩)))

#print axioms solveNew
end Safe.UR
