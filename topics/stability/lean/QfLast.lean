import QfProject

/- The final mixed value can be left pending. At its first subsequent use,
   a single purchase reveals all its components, even with a repeated parent. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}
variable {l m p : List Rat} {v w r s : Rat} {k : Nat}

theorem Know.undo_sum (p : SignedPower r) (u : Know l w)
    (h : r*v+w=0) : Know l v := by
  have e : r*v= -w := by grind only
  apply Know.unscale (r:=r) _ p
  rw [e,show -w=(-1)*w by grind only]
  exact u.scale (Dyadic.neg Dyadic.one)

theorem not_know_active (u : ¬Know l (comp q d x i)) : Active q x i := by
  apply Classical.byContradiction;intro h
  exact u (.inl (comp_zero h _))

theorem no_translation (P : Int→Prop) (L : List Int)
    (h : ∀ j, P j → j∈L) (step : ∀ j,P j→P (j+t))
    (p : P i) : t=0 := by
  let s:=L.filter (fun j=>decide (P j))
  have spec : ∀ j, j∈s ↔ P j := by
    intro j
    simp only [s,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun a=>⟨h _ a,a⟩⟩
  have ne:s≠[]:=List.length_pos_iff.mp (List.length_pos_of_mem ((spec _).mpr p))
  have f : ∀ j∈s, j+t∈s:=fun _ a=>(spec _).mpr (step _ ((spec _).mp a))
  have w:=List.min_le_of_mem (f _ (List.min_mem ne))
  have z:=List.le_max_of_mem (f _ (List.max_mem ne))
  omega

namespace Edge

theorem off (_e : Edge x y z a b) (s0 : Simple q z)
    (live : Active q z i) (miss : ¬Know l (comp q d x j))
    (atout : Know l (comp q d x (i-a.s))) (n : q≠0) :
    ¬Active q z (j+a.s) := by
  intro act
  apply miss
  have r:=sub_congr (s0.eq live act) a.s
  rw [show j+a.s-a.s=j by omega] at r
  exact atout.shift n r

theorem off_cancel (e : Edge x y z a b) (z0 : ¬Active q z (j+a.s))
    (miss : ¬Know l (comp q d x j)) :
    ¬Know l (comp q d y (j+(a.s-b.s))) := by
  intro k
  apply miss
  have h:= (e.component q d (j+a.s)).symm.trans (comp_zero z0 d)
  rw [show j+a.s-a.s=j by omega,show j+a.s-b.s=j+(a.s-b.s) by omega] at h
  exact Know.undo_sum e.ca (k.scale e.cb) h

theorem off_nonzero (e : Edge x y z a b) (z0 : ¬Active q z (j+a.s))
    (w : Poly.coeff x j≠0) : Poly.coeff y (j+(a.s-b.s))≠0 := by
  intro k
  have h := e.coeff (j+a.s)
  rw [show j+a.s-a.s=j by omega,show j+a.s-b.s=j+(a.s-b.s) by omega,
    k,Rat.mul_zero,Rat.add_zero] at h
  exact z0 ⟨_,rfl,h.symm ▸ prod_ne e.ca.unit.ne w⟩

theorem different (e : Edge x y z a b) (s0 : Simple q z)
    (live : Active q z i) (atout : Know l (comp q d x (i-a.s))) (n : q≠0)
    (other : Shows l q d y) : Shows l q d x := by
  intro j
  apply Classical.byContradiction
  intro miss
  exact e.off_cancel (e.off s0 live miss atout n) miss (other _)

theorem repeated (e : Edge x x z a b) (s0 : Simple q z)
    (live : Active q z i) (atout : Know l (comp q d x (i-a.s))) (n : q≠0) :
    Shows l q d x := by
  intro j
  apply Classical.byContradiction
  intro miss
  let bad := fun u=>Poly.coeff x u≠0 ∧ ¬Know l (comp q d x u)
  obtain ⟨v,eq,nz⟩:=not_know_active miss
  have bv:bad v:=⟨nz,fun w=>miss (w.shift n eq)⟩
  have prop : ∀ u,bad u → bad (u+(a.s-b.s)) := by
    intro u p
    have k:=e.off s0 live p.2 atout n
    exact ⟨e.off_nonzero k p.1,e.off_cancel k p.2⟩
  have r:=no_translation bad (x.map Mon.s) (fun _ p=>coeff_witness p.1) prop bv
  have r0:a.s=b.s:=by omega
  have mult : ∀ w, Poly.coeff z w = (a.r+b.r)*Poly.coeff x (w-b.s) := by
    intro w;rw [e.coeff,r0,Rat.add_mul]
  have br : a.r+b.r≠0 := by
    obtain ⟨w,t⟩:=e.nz
    intro f;apply t;rw [mult,f,Rat.zero_mul]
  have k:=e.off s0 live bv.2 atout n
  apply k
  refine ⟨v+a.s,rfl,?_⟩
  rw [mult,show v+a.s-b.s=v by omega]
  exact prod_ne br nz
end Edge

structure Pending (l : List Rat) (q d : Int) (G : Cells) (v : Poly) : Prop where
  mixed : ¬Simple q v
  other : ∀ x∈G,x≠v→Shows l q d x
  buy : ∀ m,l⊆m→RationalRun m→∀ i,∃ p,Add m p 1 ∧ Know p (comp q d v i)

variable {a0 : Poly}

theorem Pending.extend (D : Pending l q d G a0) (sub : l⊆m)
    (live : Shows m q d z) : Pending m q d (z::G) a0 := by
  refine ⟨D.mixed,?_,fun _ a=>D.buy _ (List.Subset.trans sub a)⟩
  intro u h e
  rcases List.mem_cons.mp h with rfl|h
  · exact live
  exact (D.other _ h e).mono sub

theorem Edge.defer (e : Edge x y z a b) (v : Covers l q d G) (hx : x∈G) (hy : y∈G)
    (t : ¬Simple q z) : Pending l q d (z::G) z := by
  refine ⟨t,?_,fun _ s u i=>e.one u ((v _ hx).mono s) ((v _ hy).mono s) i⟩
  intro w h ne
  exact v _ ((List.mem_cons.mp h).resolve_left ne)

theorem Pending.reveal (D : Pending l q d G x) (h : RationalRun l)
    (n : q≠0) (e : Edge x y z a b) (hy : y∈G) (s0 : Simple q z) :
    ∃ m, Add l m 1 ∧ Covers m q d G := by
  obtain ⟨i,hi⟩:=e.nz
  have act : Active q z i:=⟨i,rfl,hi⟩
  obtain ⟨m,w,u⟩:=D.buy l (List.Subset.refl _) h (i-a.s)
  have charge : Shows m q d x := by
    by_cases c:y=x
    · subst y;exact e.repeated s0 act u n
    exact e.different s0 act u n ((D.other _ hy c).mono w.sub)
  refine ⟨m,w,?_⟩
  intro v v0
  by_cases c:v=x
  · exact c.symm ▸ charge
  exact (D.other _ v0 c).mono w.sub

/-- Covered list, possibly with a reserved gate for one mixed value. -/
def Ready (q d : Int) (G : Cells) (k : Nat) :=
  ∃ l, RationalRun l ∧
    ((l.length≤k ∧ Covers l q d G) ∨
     (l.length+1≤k ∧ ∃ v,Pending l q d G v))

theorem Ready.mono {s : Nat} (r : Ready q d G k) (le : k≤s) : Ready q d G s := by
  obtain ⟨l,h,⟨a,f⟩|⟨a,f⟩⟩:=r
  · exact ⟨l,h,.inl ⟨by omega,f⟩⟩
  exact ⟨l,h,.inr ⟨by omega,f⟩⟩

theorem Ready.simple (r : Ready q d G k) (n : q≠0)
    (hx : x∈G) (hy : y∈G) (e : Edge x y z a b) (s0 : Simple q z) :
    Ready q d (z::G) (k+1) := by
  have move : ∀ l, RationalRun l → l.length≤k → Covers l q d G →
      Ready q d (z::G) (k+1) := by
    intro u run bound cov
    obtain ⟨m,s,c⟩:=e.simple run (cov _ hx) (cov _ hy) n s0
    have w:=s.bound
    exact ⟨m,s.run,.inl ⟨by omega,(cov.mono s.sub).extend c⟩⟩
  obtain ⟨l,h,⟨len,f⟩|⟨len,x₀,D⟩⟩:=r
  · exact move l h len f
  by_cases xeq:x=x₀
  · subst x₀
    obtain ⟨m,w,c⟩:=D.reveal h n e hy s0
    exact move m w.run (Nat.le_trans w.bound len) c
  by_cases yeq:y=x₀
  · subst x₀
    obtain ⟨m,w,c⟩:=D.reveal h n e.flip hx s0
    exact move m w.run (Nat.le_trans w.bound len) c
  obtain ⟨m,w,c⟩:=e.simple h (D.other _ hx xeq) (D.other _ hy yeq) n s0
  exact ⟨m,w.run,.inr ⟨by have:=w.bound;omega,_,D.extend w.sub c⟩⟩

theorem Ready.outputs (r : Ready q d G k) :
    ∃ l, RationalRun l ∧ l.length≤k ∧ ∀ x∈G,Simple q x → Shows l q d x := by
  obtain ⟨l,h,⟨len,f⟩|⟨len,u,D⟩⟩:=r
  · exact ⟨l,h,len,fun x hx _=>f x hx⟩
  refine ⟨l,h,by omega,?_⟩
  intro x hx e
  exact D.other _ hx (fun a=>D.mixed (a ▸ e))

#print axioms Edge.repeated
#print axioms Ready.simple
end
end Breakpoint.Project
