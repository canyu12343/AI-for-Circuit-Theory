import SkGrid
import SkSlotsBase

namespace Single.Grid
variable {t:List Nat} {x y v w:Nat} (G:Grid)

theorem mate_at (zero:G.colMark 0=0)
    (hx:G.valid x) (anchor:G.frame.anchor x=true) (hv:G.hit x v) :
    G.valid (x+3*(G.colMark v-G.colMark 0)) ∧
    G.row (x+3*(G.colMark v-G.colMark 0))=G.row x ∧
    G.col (x+3*(G.colMark v-G.colMark 0))=v:=by
  obtain ⟨hr,_,_,eq⟩:=G.info hx
  have cx:=G.anchor_iff.mp anchor
  rw [cx.1,point,zero] at eq
  have e:x+3*(G.colMark v-G.colMark 0)=G.point (G.row x) v:=by
    rw [point,zero]
    omega
  rw [e]
  exact ⟨⟨_,_,hr,hv.1,.inr hv.2.2,rfl⟩,G.coordinates hr hv.1 (.inr hv.2.2)⟩

theorem positive_gap (zero:G.colMark 0=0) (hv:G.hit x v) :
    3≤3*(G.colMark v-G.colMark 0):=by
  have c:=hv.1
  have nz:=hv.2.1
  have ne:G.colMark v≠G.colMark 0:=
    fun eq=>nz (inject G.colDiff c (by omega:0<G.cols) eq)
  omega

/-- On a complete valid list, the selected endpoint of an edge has a
    distinct, non-anchor mate in exactly the same row. -/
theorem slots (zero:G.colMark 0=0) (full:∀x,x∈t↔G.valid x) :
    G.frame.Slots t (fun v=>3*(G.colMark v-G.colMark 0)):=by
  constructor
  · intro x hx ax v hv
    have h:G.hit x v:=hv
    obtain ⟨m,_,eq⟩:=G.mate_at zero ((full x).mp hx) ax h
    refine ⟨(full _).mpr m,?_⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    exact h.2.1 (eq.symm.trans (G.anchor_iff.mp yes).1)
  intro x hx ax y hy ay v w xv yw sameMate
  have vX:=(full x).mp hx
  have vY:=(full y).mp hy
  have left:=(G.mate_at zero vX ax xv).2.1
  have right:=(G.mate_at zero vY ay yw).2.1
  have rr:G.row x=G.row y:=left.symm.trans ((congrArg G.row sameMate).trans right)
  exact G.same vX vY rr ((G.anchor_iff.mp ax).1.trans (G.anchor_iff.mp ay).1.symm)

theorem slots_of_good (zero:G.colMark 0=0) (good:G.frame.Good t)
    (full:∀x,G.valid x→x∈t) :
    G.frame.Slots t (fun v=>3*(G.colMark v-G.colMark 0)):=
  G.slots zero (fun x=>⟨good.2 x,full x⟩)

theorem explicit_slots {rows cols:Nat} {edge:Nat→Nat→Prop}
    (simple:SimpleRows rows cols edge)
    (full:∀x,x∈t↔(explicit rows cols edge simple).valid x) :
    (explicit rows cols edge simple).frame.Slots t (fun v=>3*ruler cols v):=by
  have a:=(explicit rows cols edge simple).slots (ruler_zero cols) full
  simpa only [explicit,ruler_zero,Nat.sub_zero] using a

/-- A list of distinct valid coordinates automatically meets both
    versions of the spacing hypothesis used by the arithmetic proof. -/
theorem valid_gap (hx:G.valid x) (hy:G.valid y) (ne:x≠y) :
    x+3≤y ∨ y+3≤x:=by
  obtain ⟨_,_,_,_,_,rfl⟩:=hx
  obtain ⟨_,_,_,_,_,rfl⟩:=hy
  exact G.point_gap ne

theorem spaced (good:G.frame.Good t) :
    t.Pairwise (fun i j=>i+3≤j ∨ j+3≤i):=by
  induction t with
  | nil=>exact .nil
  | cons x t ih=>
    obtain ⟨notin,nd⟩:=List.nodup_cons.mp good.1
    obtain ⟨vx,vt⟩:=List.forall_mem_cons.mp good.2
    refine List.pairwise_cons.mpr ⟨?_,ih ⟨nd,vt⟩⟩
    intro y my
    exact G.valid_gap vx (vt y my) (fun e=>notin (e.symm ▸ my))

theorem spaced_two (good:G.frame.Good t) :
    t.Pairwise (fun i j=>i+2≤j ∨ j+2≤i):=
  (G.spaced good).imp (by intros;omega)

#print axioms slots
#print axioms explicit_slots
#print axioms spaced
end Single.Grid
