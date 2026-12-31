import BiVal
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

/-- Slack at each target after entering all its cuts. -/
def slack (z:Int) : Nat :=
  if z∈[7,19,27,103,199] then 2 else
  if z∈[5,13,41,43,79,101,137,331,1097] then 3 else
  if z∈[21,45,61,113,133,333,613] then 4 else 5

def due (z:Int) : Int := q25 z + contributions cuts25 ⟨1,1,0,0,.plus,z⟩

theorem ledger (a:z∈filter15) : 2≤slack z ∧ due z+slack z=span z:=by
  have tab:∀z∈filter15,2≤slack z ∧ due z+slack z=span z:=by decide +kernel
  exact tab _ a

theorem contrib_limit (z:Int) (a:c.z=z) :
    q25 c.z+contributions cuts25 c≤due z:=by
  subst z
  have ub (L:List Cut) (u:L.all (active filter15)=true) :
      contributions L c≤contributions L ⟨1,1,0,0,.plus,c.z⟩:=by
    induction L with
    | nil=>exact Int.le_refl _
    | cons k l ih=>
      rw [List.all_cons] at u
      obtain ⟨g,lok⟩:=Bool.and_eq_true_iff.mp u
      have root:1∉k.1:=of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
      have cmp:crosses k c≤crosses k ⟨1,1,0,0,.plus,c.z⟩:=by
        simp only [crosses,root,not_false_eq_true,and_true]
        split <;> split <;> first | omega | grind
      simp only [contributions,List.map_cons,List.sum_cons]
      exact Int.add_le_add cmp (ih lok)
  exact Int.add_le_add_left (ub _ active25) _

theorem contrib_zero (a:2048≤c.z) : contributions cuts25 c=0:=by
  have data:∀s∈cuts25,∀x∈s.1,x<2048:=by decide +kernel
  have step (L:List Cut) (h:∀s∈L,∀x∈s.1,x<2048) : contributions L c=0:=by
    induction L with
    | nil=>rfl
    | cons s l ih=>
      have left:crosses s c=0:=by
        apply ite_eq_right
        intro bad
        have:=h _ List.mem_cons_self _ bad.1
        omega
      have right:=ih (fun t m=>h t (List.mem_cons_of_mem _ m))
      simp only [contributions,List.map_cons,List.sum_cons,left,Int.zero_add]
      exact right
  exact step _ data

theorem no_high (a:2048≤h) : h∉pool:=by
  intro u;have:=(small u).2.2.1;omega

def loss (pivot:Int) (p:Nat) (z:Int) : Int :=
  if z=pivot then max 0 ((p:Int)-slack z)
  else max 0 ((v (pivot-z):Int)-slack z)

def bill (r:Int→Int):Int:=(filter15.map r).sum

theorem loss_nonneg (x:Int) (p:Nat) (z:Int) : 0≤loss x p z:=by
  rw [loss];split <;>omega

theorem split_offset (L:List Int) (r t:Int→Int) :
    (L.map (fun z=>r z-t z)).sum=(L.map r).sum-(L.map t).sum:=by
  induction L with
  | nil=>rfl
  | cons z L ih=>rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,
      List.sum_cons,List.sum_cons,ih];omega

theorem charge_pivot (a:x∈filter15) (m:slack x<p) :
    bill (loss x p)≤(p:Int)+5:=by
  have t:∀z∈filter15,bill (loss z 0)-(slack z:Int)≤5:=by decide +kernel
  have eq {L:List Int} (nd:L.Nodup) :
      (L.map (loss x p)).sum≤(L.map (loss x 0)).sum+((p:Int)-slack x):=by
    induction L with
    | nil=>simp only [List.map_nil,List.sum_nil];omega
    | cons z l ih=>
      obtain ⟨miss,rest⟩:=List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      by_cases h:z=x
      · subst z
        have same:l.map (loss x p)=l.map (loss x 0):=by
          apply List.map_congr_left
          intro z u
          have ne:z≠x:=fun e=>miss (e ▸ u)
          rw [loss,loss,ite_eq_right ne,ite_eq_right ne]
        rw [same,loss,loss,ite_eq_left rfl,ite_eq_left rfl];omega
      rw [loss,loss,ite_eq_right h,ite_eq_right h]
      have:=ih rest
      omega
  have q:=t _ a
  have w:=eq (List.nodup_cons.mp labels25).2
  unfold bill at *
  omega

theorem charge_small (a:y=5 ∨ y=7) : bill (loss y 0)≤7:=by
  rcases a with rfl|rfl <;> decide +kernel

theorem old_price (valid:c.ok) (ux:c.x∈pool) (uy:c.y∈pool)
    (z:c.z∈filter15) (nx:c.z≠c.x) (ny:c.z≠c.y) :
    safe c=true ∧ q25 c.z+contributions cuts25 c≤offset c:=by
  have nr:c.z≠1:=fun t=>(List.nodup_cons.mp labels25).1 (t ▸ z)
  have checked:=all25.covers c valid ux uy (target z) nr nx ny
  have d:=Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  exact ⟨d.1,of_decide_eq_true d.2⟩

end LP.Wide
