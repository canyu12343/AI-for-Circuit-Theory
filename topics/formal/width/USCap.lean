import USRepair
namespace Safe.US
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

open Safe.Seven.Graph
variable {T L l : List Int} {ord : Int→Nat} {U : Nat}

def Limited (w:Nat) (x y z:Int) := CapGate (cost w) (·≤cost w) x y z

theorem exch {x y z:Int} {P:Nat→Prop} (e : Shift P x y z) : Shift P x z y := by
  obtain ⟨p,hp,kp,v⟩:=e
  exact ⟨p,hp,kp,by omega⟩

theorem Limited.swap (v:Limited w x y z) : Limited w y x z := by
  rcases v with k|k|k
  · exact .inr (.inl k)
  · exact .inl k
  exact .inr (.inr (exch k))

theorem Limited.pivot (v:Limited w x y z) : Limited w z x y := by
  rcases v with k|k|k
  · exact .inr (.inl (exch k))
  · exact .inr (.inr (exch k))
  exact .inl k

theorem Limited.change (v:Limited w x y z) (h:Same a b x y) : Limited w a b z := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact v
  exact v.swap

theorem cap_clean (c:Circuit l) (cl:Clean l) (sub:1::l⊆L)
    (ok:∀x∈L,∀y∈L,∀z∈L,x≠z→y≠z→Gate x y z→Limited w x y z) :
    Capped (cost w) (·≤cost w) l := by
  induction c with
  | root => exact .root
  | @push a b z t prev ha hb g p o ih =>
    have small : 1::t⊆L := fun _ h=>sub (through _ h)
    have na:a≠z:=fun e=>cl.fresh (e ▸ ha)
    have nb:b≠z:=fun e=>cl.fresh (e ▸ hb)
    exact .push (ih cl.tail small) ha hb (ok a (small ha) b (small hb) z (sub (by simp)) na nb g) p o

theorem Scene.table_cap (v:Scene w M J H a B C d b c η p r s)
    (tab:Table M J H a B C d) (ok:Enough w M J p r s) (pair:Pair M J H x y) :
    Limited w x y H := by
  obtain ⟨_,kp,kr,ks⟩:=ok
  rcases tab x y pair with left|mid|last
  · have e := v.eq1
    have eb := v.sb'
    unfold Signed at eb
    exact Limited.change (.inl ⟨p,v.pp,kp,by omega⟩) left
  · have e := v.eq2
    have ec := v.sc'
    unfold Signed at ec
    exact Limited.change (.inl ⟨r,v.pr,kr,by omega⟩) mid
  have e := v.eq3
  exact Limited.change (.inr (.inl ⟨s,v.ps,ks,by rcases v.sign with h|h <;> subst η <;> omega⟩)) last

theorem Scene.all_cap (v:Scene w M J H a B C d b c η p r s)
    (fr:Graph.Frame M J H T L ord)
    (tab:Table M J H a B C d) (ok:Enough w M J p r s)
    (x:Int) (hx:x∈L) (y:Int) (hy:y∈L) (z:Int) (hz:z∈L)
    (nx:x≠z) (ny:y≠z) (g:Gate x y z) : Limited w x y z := by
  by_cases zh:z=H
  · subst z; exact v.table_cap tab ok ⟨fr.allowed hx nx,fr.allowed hy ny,g⟩
  by_cases xh:x=H
  · subst x
    have yh:y≠H := by
      intro e
      subst y
      have t := fr.low _ hz zh
      exact twice_impossible t.1 t.2.2 t.2.1 fr.odd g
    exact (v.table_cap tab ok ⟨fr.allowed hy yh,fr.allowed hz zh,Safe.Dyad.gate_rot g⟩).pivot
  by_cases yh:y=H
  · subst y
    exact (v.table_cap tab ok ⟨fr.allowed hx xh,fr.allowed hz zh,Safe.Dyad.gate_rot g.swap⟩).pivot.swap
  have bound (a:Int) (ha:a∈L) (na:a≠H) : 0<a ∧ a<2^(cost w) := by
    refine ⟨(fr.low _ ha na).1,?_⟩
    have k := up (show w+w≤cost w by unfold cost;omega)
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
  · exact .inl (Safe.Dyad.sc_bound sx.1 sy sz g)
  · exact .inr (.inl (Safe.Dyad.sc_bound sy.1 sx sz g))
  exact .inr (.inr (Safe.Dyad.sc_bound sz.1 sx sy g))

#print axioms Scene.all_cap
end Safe.US
