import GcCross
namespace Fixed.Tri
open Low Ratios
open Single (ss)
variable {m i j k n l : Nat} {A D U V : List Nat} {L R W : Digits}

theorem pay_both (a : Paid A (D++U)) (s : V⊆A)
    (c : ∀ x∈V,∀ y∈D,¬close x y) : Paid V U := by
  intro x m
  obtain ⟨y,p,l,r⟩:=a x (s m)
  rcases List.mem_append.mp p with q|q
  · exact (c x m y q (by unfold close;omega)).elim
  exact ⟨y,q,l,r⟩

theorem noMix (hi : i<2*m) (hj : j<2*m) (ne : i≠j)
    (h1 : L.map Prod.snd=row m i n) (h2 : R.map Prod.snd=row m j l)
    (z : ss L+ss R+ss W=0) (g : W.length=4) : False := by
  have len (a b : Nat) : (row m a b).length=4 := by simp [row,ask]
  have n1 : L.length=4 := by simpa using (congrArg List.length h1).trans (len i n)
  have n2 : R.length=4 := by simpa using (congrArg List.length h2).trans (len j l)
  have x := apart_row hi n
  have y := apart_row hj l
  have f := charge (w:=L) (l:=R++W) (by rw [sum_append,sum_append];omega)
    (by rw [List.length_append];omega) (by rwa [h1])
  have v := charge (w:=R) (l:=L++W) (by rw [sum_append,sum_append];omega)
    (by rw [List.length_append];omega) (by rwa [h2])
  rw [List.map_append,h1,h2] at f v
  obtain ⟨S,a,b,c,d⟩:=select3 (D:=row m j l) x (len _ _) (fun _ u _ r _ q _ t h g =>
    (oneCross hi hj ne u r q t h g).1)
  obtain ⟨T,e,h,p,q⟩:=select3 (D:=row m i n) y (len _ _) (fun _ u _ r _ q _ t h g =>
    (oneCross hj hi ne.symm u r q t h g).1)
  have sep : Apart (S++T) := List.pairwise_append.mpr ⟨b,h,fun i m j z=>d i m j (e z)⟩
  have fin := sep.pay (L:=W.map Prod.snd) (by
    intro i m
    exact (List.mem_append.mp m).elim (pay_both f a d i) (pay_both v e q i))
  rw [List.length_append,List.length_map] at fin
  omega

def signedTarget (b : Bool) (m i n : Nat) : Digits := shiftBy ⟨b,n⟩ (colored (ask m i))
theorem indices (b : Bool) (m i n : Nat) :
    (signedTarget b m i n).map Prod.snd=row m i n := by
  simp [signedTarget,shiftBy,colored,row,Function.comp_def,Nat.add_comm]

theorem cannotPair {z : Int} (hi : i<2*m) (hj : j<2*m)
    (v : Few z 4) (g : Gate z (T m i) (T m j)) : i=j := by
  obtain ⟨W,c,y⟩ := v
  obtain ⟨a,b,n,h⟩ := (g.transfer y (.same _) (.same _)).scalePos
  apply Classical.byContradiction;intro ne
  apply noMix (W:=shiftBy a W) hi hj ne (indices b.sign m i b.n) (indices false m j n)
  · unfold signedTarget
    rw [sum_shift,sum_shift,sum_shift,colored_sum,colored_sum]
    change b.weight*T m i+(-((2:Int)^n))*T m j+_=_
    rw [Int.neg_mul];omega
  simp [shiftBy,c]
end Fixed.Tri
