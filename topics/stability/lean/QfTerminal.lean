import QfPurchase

/- Resolve the first use of the fourth mixed cell. The temporary
   over-budget run is used only to rule out coincidences of classes. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

variable {H J T U V X Y A B P : Poly} {c e f g : Mon} {F R L : Cells} {bgt : Nat}


theorem Excludes.of_single {w : Rat}
    (fresh : ∀ i,Active q H i → ¬ Know l (comp q d H i))
    (new : Absent q d w H) (c : Shows (w::l) q d J) :
    Excludes q d H J := by
  intro i hi j e
  rcases (c j).of_class e with z|⟨x,p,h⟩
  · exact fresh _ hi (.inl z)
  rcases List.mem_cons.mp p with rfl|p
  · exact new i h.symm
  exact fresh _ hi (.inr ⟨_,p,h⟩)

theorem still_fresh (n : q≠0) (t : Tail q F L)
    (old : ¬ Know l v) (cov : Covers l q d G)
    (k : Know m v) (late : ∀ z∈L,¬Shows m q d z) :
    ∀ z∈L++G,Absent q d v z := by
  intro z hz
  rcases List.mem_append.mp hz with a|a
  · exact abs_later n (fun e=>old (.inl e)) k (t.simplicity _ a) (late _ a)
  exact abs_known old (cov _ a)

theorem resolve (n : q≠0) (d : Int) : Terminal q d := by
  intro G H J T Y f g L formal two bh mh sep bj mj iy exit sT tail
  have t : Tail q (J::H::G) (T::L) := .step ⟨_,List.mem_cons_self,_,iy,_,_,exit⟩ sT tail
  apply Classical.byContradiction
  intro fail
  have cost : ∀ m,RationalRun m → Covers m q d (H::G) → G.length+2≤m.length := by
    intro m r c
    apply Nat.le_of_not_gt;intro bad
    exact fail (t.ready n ⟨_,r,.inr ⟨by omega,_,bj.pending c mj⟩⟩)
  obtain ⟨l,I⟩:=Invoice.exists_full formal n d
  obtain ⟨X,hx,Z,hz,a,b,hh⟩:=bh
  have h:=I.saturated n two hh hx hz cost
  have stock:=h.stock formal two I n hx hz hh sep
  obtain ⟨p,v,u⟩:=hh.pay I.run (I.all _ hx) (I.all _ hz) n
  have cov : Covers p q d (H::G):=(I.all.mono v.sub).extend u
  have budget:=h.budget
  have pl : p.length≤G.length+2:=by
    have:=v.bound
    have:=(hh.price q).2.1
    have:=h.wx
    omega
  obtain ⟨i,live⟩:=exit.live q
  have new : ¬Know p (comp q d J (i-f.s)) := by
    intro k
    exact fail (t.full n v.run (cov.extend (exit.opening n iy sT live cov k)) pl)
  obtain ⟨m,w,all⟩:=(bj.pending cov mj).reveal v.run n exit iy sT
  have late:=t.late n w.run all (by have:=w.bound;omega) fail
  have oldH : ∀ y∈(T::L)++G, Excludes q d H y :=
    fun y cy j hj=>still_fresh n t (h.fresh _ hj) I.all ((u j).mono w.sub) late y cy
  have oldS:=still_fresh n t (fun k=>new (Know.mono (l:=l) k v.sub)) I.all
    (all _ List.mem_cons_self (i-f.s)) late
  have apart:=abs_known new u
  apply fail
  by_cases joint : Y=H
  · subst Y
    have j : Joint q d H J T f g i :=
      ⟨h.clear,mj,exit,live,sT,fun z=>new (.inl z),apart⟩
    have later : ¬Know m (comp q d T i) :=
      fun k=>late _ List.mem_cons_self (Shows.of_one sT n live k)
    have right:=(exit.both (all _ List.mem_cons_self) (u.mono w.sub) later).2
    obtain ⟨A,z,k⟩:=stock.joint bj cov new exit live sT right
    have ok : Adapt q d H J (L++(T::G)) A :=j.adapt (F:=L++(T::G)) n k
      (fun _ a=>⟨oldH _ ((reassoc _ _ _).sym.sub a),oldS _ ((reassoc _ _ _).sym.sub a)⟩)
    have bnd : A.length≤G.length+2+1:=by have:=z.bound;omega
    have out:=(tail.mono (SameG.swap2 G T J H).sub).bypass mh mj z.run
      ((I.all.mono z.sub).extend k) bnd ok
    exact (out.mono ((SameG.swap2 _ _ _ _).app L).sub (Nat.le_refl _)).prev
  have mem : Y∈J::G:=by simp only [List.mem_cons] at iy ⊢;grind
  have known : Shows (comp q d J (i-f.s)::l) q d J :=
    exit.opening n mem sT live (I.all.mono (List.subset_cons_of_subset _ (List.Subset.refl _)))
      (Know.of_mem List.mem_cons_self)
  have dis:=Excludes.of_single h.fresh apart known
  obtain ⟨A,z,k⟩:=stock.single bj cov new dis
  have g0:=I.all.mono z.sub
  exact t.bypass mh mj z.run g0 (by have:=z.bound;omega)
    (adapt_single n h.clear.sep (exit.opening n mem sT live g0 k) dis oldH)

#print axioms resolve
end
end Breakpoint.Project
