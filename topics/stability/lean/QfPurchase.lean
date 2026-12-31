import QfStock

/- Joint exits. For width two, all uses of H needed to compute the exit
   have the same center. At width three and above a repeated parent of
   a repeated parent permits a change in the order of multiplication. -/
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


theorem Stock.at_center (s0 : Stock l q d G H)
    (ix : X∈H::G) (iy : Y∈H::G) (birth : Edge X Y J c e)
    (cov : Covers p q d (H::G)) (new : ¬Know p (comp q d J (i-f.s)))
    (exit : Edge J H T f g) (live : Active q T i) (simple : Simple q T)
    (right : Active q H (i-g.s)) (wh : width q H=2)
    (sub : l⊆m) (unit : Know m (comp q d H (i-g.s))) :
    Know m (comp q d X (i-f.s-c.s)) := by
  obtain ⟨x,y⟩:=birth.both (cov _ ix) (cov _ iy) new
  have wy:=s0.cap _ iy
  rw [wh] at wy
  by_cases r:X=H
  · subst X
    have t:=pair_joint birth exit live simple wh wy (s0.sep wh) x y right
    exact unit.shift s0.nz t.symm
  exact (s0.all _ ((List.mem_cons.mp ix).resolve_left r) _).mono sub

theorem Stock.joint (s0 : Stock l q d G H) (b0 : Born (H::G) J)
    (cov : Covers p q d (H::G)) (new : ¬Know p (comp q d J (i-f.s)))
    (exit : Edge J H T f g) (live : Active q T i) (simple : Simple q T)
    (right : Active q H (i-g.s)) :
    ∃ m,Add l m (width q H+1) ∧ Shows m q d T := by
  obtain ⟨X,ix,Y,iy,c,e,birth⟩:=b0
  by_cases wh:width q H=2
  · obtain ⟨m,w,v⟩:=s0.buy _ (List.Subset.refl _) s0.run (i-g.s)
    have x:=s0.at_center ix iy birth cov new exit live simple right wh w.sub v
    have y:=s0.at_center iy ix birth.flip cov new exit live simple right wh w.sub v
    obtain ⟨_,u,j⟩:=birth.pick w.run x y
    obtain ⟨_,t,k⟩:=exit.pick u.run j (v.mono u.sub)
    exact ⟨_,((w.chain u).chain t).weaken (by omega),Shows.of_one simple s0.nz live k⟩
  have wide : 3≤width q H:=by have:=s0.many;omega
  by_cases same:X=H ∧ Y=H
  · obtain ⟨x,y⟩:=same
    subst X Y
    obtain ⟨A,m,_,_,e⟩:=s0.square wide
    obtain ⟨_,k,o⟩:=norm_compress s0.nz e birth exit simple s0.run (s0.all _ m)
    exact ⟨_,k.weaken (by omega),o⟩
  obtain ⟨_,w,j⟩:=s0.quick ix iy birth same (i-f.s)
  obtain ⟨_,u,v⟩:=s0.buy _ w.sub w.run (i-g.s)
  obtain ⟨_,t,k⟩:=exit.pick u.run (j.mono u.sub) v
  exact ⟨_,((w.chain u).chain t).weaken (by omega),Shows.of_one simple s0.nz live k⟩

#print axioms Stock.joint
end
end Breakpoint.Project
