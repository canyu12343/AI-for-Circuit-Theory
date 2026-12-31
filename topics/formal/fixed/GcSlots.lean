import GaAsk
import GcMode

namespace Fixed.Tri
open Ratios Low
variable {x y w v k t i j m : Nat}

private theorem rest {a b c e n p q f : Nat}
    (h : [a,b,c,e].Perm [n,p,q,f]) (a1 : c=q) (a2 : e=f) :
    (a=n ∧ b=p) ∨ (a=p ∧ b=n) := by
  rw [a1,a2] at h
  have g : [a,b].Perm [n,p] := (List.perm_append_right_iff [q,f]).mp h
  have u := g.symm.subset (a:=n) (by simp)
  have v := g.symm.subset (a:=p) (by simp)
  have s := g.subset (a:=a) (by simp)
  have z := g.subset (a:=b) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u v s z
  grind

theorem recognize (hi : i<2*m) (hj : j<2*m) (large : 3*B m<x)
    (wt : t≤20)
    (e : [k%x,(k+y)%x,w%x,(w+h m j)%x].Perm ( (ask m i).map (·+t))) :
    ((k+y)%x=k%x+d m i ∨ (k+y)%x+d m i=k%x) ∧ k%x+5≤x := by
  obtain ⟨a,b,g,_⟩ := tag_order hi hj
  have smax := sh_small hi
  have zp := h_pos m j
  have bp : 40 < B m := by unfold B Q;omega
  have el : w%x ∈ (ask m i).map (·+t) := e.subset (by simp)
  obtain ⟨z,l,eq⟩ := List.mem_map.mp el
  have li := ask_span hi _ l
  have ew : (w+h m j)%x = w%x+h m j := by
    rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : w%x+h m j<x)]
  have er : (w+h m j)%x ∈ (ask m i).map (·+t) := e.subset (by simp)
  obtain ⟨q,r,eq'⟩ := List.mem_map.mp er
  have H := h_only hi hj (q:=z) ⟨l,by rw [show z+h m j=q by omega];exact r,zp⟩
  simp only [ask,List.map_cons,List.map_nil,Nat.zero_add] at e
  have p := rest e (by omega) (by omega)
  omega
end Fixed.Tri
