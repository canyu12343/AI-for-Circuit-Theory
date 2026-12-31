import CyclicSharper

/-!
For a sign determinant of order five, changing one entry affects
every extremum. This fact gives a strictly smaller box estimate.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {I : Type} {rs : List I} {A B : List (Vec I)} {x y : Vec I} {j : I}

private theorem vanishes (h : x∈A) (rs : List I) : minor (x::A) rs=0 := by
  exact Classical.byContradiction (fun n => (List.nodup_cons.mp (minor_unique n)).1 h)

private theorem close_by (s : Signs A) (len : A.length=5) (l : rs.length=5)
    (hx : x∈A) (hy : y∈A) (ne : x≠y)
    (close : weight (fun i => x i-y i) rs ≤ 2 ∨ weight (fun i => x i+y i) rs ≤ 2) :
    (minor A rs).natAbs ≤ 32 := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have p : (a++x::b).Perm (x::(a++b)) := List.perm_middle
  have m := (List.mem_cons.mp (p.mem_iff.mp hy)).resolve_left (Ne.symm ne)
  have len' := p.length_eq
  have h : Signs (a++b) := fun z hz => s _ (p.mem_iff.mpr (List.mem_cons_of_mem _ hz))
  have lc : (a++b).length=4 := by simp only [List.length_cons] at len'; omega
  have g : ∀ v : Vec I, weight v rs ≤ 2 → (minor (v::(a++b)) rs).natAbs ≤ 32 := by
    intro v w
    have estimates : ∀ t, t.Sublist rs → t.length+1=rs.length →
        (minor (a++b) t).natAbs ≤ 16 := by
      intro t _ ht
      have k := signs_small h (rs:=t) (by omega)
      rw [lc,show cube 4=16 by decide] at k
      exact k
    exact Nat.le_trans (ext_sub v estimates) (Nat.mul_le_mul_right 16 w)
  rw [abs_perm p]
  rcases close with c|c
  · have e := g _ c
    have u := minor_sub [] (a++b) x y rs
    simp only [List.nil_append,vanishes m,Int.sub_zero] at u
    rwa [u] at e
  · have e := g _ c
    have u := minor_add [] (a++b) x y rs
    simp only [List.nil_append,vanishes m,Int.add_zero] at u
    rwa [u] at e

private theorem divisible_four (s : Signs A) (len : A.length=4) (rs : List I) :
    (8:Int) ∣ minor A rs := by
  obtain _|⟨w,A⟩ := A
  · simp at len
  obtain _|⟨x,A⟩ := A
  · simp at len
  obtain _|⟨y,A⟩ := A
  · simp at len
  obtain _|⟨z,A⟩ := A
  · simp at len
  have emp : A=[] := by simpa using len
  subst A
  have step : ∀ a, Sign a → ∀ (l r : List (Vec I)), w∈l →
      minor (l++a::r) rs =
      2*minor (l++(fun i => (a i-w i)/2)::r) rs := by
    intro a sa l r aw
    have e : (fun i => 2*((a i-w i)/2)+1*w i)=a := by
      funext i
      have := sa i
      have := s w List.mem_cons_self i
      omega
    have bad : ¬(l++w::r).Nodup := by
      have p : (l++w::r).Perm (w::(l++r)) := List.perm_middle
      exact fun n => (List.nodup_cons.mp (p.nodup_iff.mp n)).1 (List.mem_append_left _ aw)
    have zero : minor (l++w::r) rs = 0 := by
      exact Classical.byContradiction (fun n => bad (minor_unique n))
    have z0 := minor_mix l r (fun i => (a i-w i)/2) w 2 1 rs
    rw [e,zero,Int.mul_zero,Int.add_zero] at z0
    exact z0
  let d := fun a : Vec I => fun i => (a i-w i)/2
  have f := step x (s _ (by simp)) [w] [y,z] (by simp)
  have g := step y (s _ (by simp)) [w,d x] [z] (by simp)
  have h := step z (s _ (by simp)) [w,d x,d y] [] (by simp)
  unfold d at g h
  simp only [List.cons_append,List.nil_append] at f g h
  rw [f,g,h]
  exact ⟨minor [w,d x,d y,d z] rs,by unfold d; omega⟩

private theorem sign_four (s : Signs A) (len : A.length=4) (l : rs.length=4)
    (zero : minor A rs=0) (hy : y∈A) (x : Vec I)
    (big : 32 < (minor (x::A) (j::rs)).natAbs) :
    2 < weight (fun i => x i-y i) rs ∧ 2 < weight (fun i => x i+y i) rs := by
  have g : ∀ v : Vec I, 32 < (minor (v::A) (j::rs)).natAbs → 2 < weight v rs := by
    intro v gt
    have estimates : ∀ t, t.Sublist rs → t.length+1=rs.length →
        (minor A (j::t)).natAbs ≤ 16 := by
      intro t _ ht
      have k := signs_small s (rs:=j::t) (by rw [List.length_cons]; omega)
      rw [len,show cube 4=16 by decide] at k
      exact k
    have w := ext_sub (m:=fun t => minor A (j::t)) v estimates
    rw [minor,ext,zero,Int.mul_zero,Int.zero_sub,Int.natAbs_neg] at gt
    omega
  have u := minor_sub [] A x y (j::rs)
  have v := minor_add [] A x y (j::rs)
  simp only [List.nil_append,vanishes hy,Int.add_zero,Int.sub_zero] at u v
  exact ⟨g _ (u.symm ▸ big),g _ (v.symm ▸ big)⟩


private def tag (a b c : Int) := if a=b then 0 else if a=c then 1 else 2

private theorem tag_rule {a b c d : Int}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1)
    (hd : d=1 ∨ d= -1) (l : a+b+c+d=0) :
    (tag a b c=0 ↔ a=b) ∧ (tag a b c=1 ↔ a=c) ∧ (tag a b c=2 ↔ a=d) := by
  unfold tag
  split
  · omega
  split <;> omega

private def rel (x y : Vec I) := fun i => x i*y i

private theorem rel_both (sx : Sign x) (sy : Sign y) (i : I) :
    (rel x y i=1 ∨ rel x y i= -1) ∧
    (((x i+y i).natAbs:Int)=1+rel x y i) ∧
    (((x i-y i).natAbs:Int)=1-rel x y i) := by
  rcases sx i with p|p <;> rcases sy i with q|q <;>
    rw [rel,p,q] <;> decide

private theorem rel_tag {a b c d : I} (sx : Sign x) (sy : Sign y)
    (m : 2 < weight (fun i => x i-y i) [a,b,c,d] ∧
          2 < weight (fun i => x i+y i) [a,b,c,d]) :
    let p := rel x y
    (tag (p a) (p b) (p c)=0 ↔ p a=p b) ∧
    (tag (p a) (p b) (p c)=1 ↔ p a=p c) ∧
    (tag (p a) (p b) (p c)=2 ↔ p a=p d) := by
  have f := rel_both sx sy a
  have g := rel_both sx sy b
  have h := rel_both sx sy c
  have k := rel_both sx sy d
  simp only [weight] at m
  exact tag_rule f.1 g.1 h.1 k.1 (by omega)

private theorem rel_same {a b c d : I} {y z : Vec I}
    (sx : Sign x) (sy : Sign y) (sz : Sign z)
    (m : ∀ i∈[a,b,c,d], (rel x y a=rel x y i ↔ rel x z a=rel x z i)) :
    (∀ i∈[a,b,c,d], y i=z i) ∨ (∀ i∈[a,b,c,d], y i= -z i) := by
  have f := (rel_both sx sy a).1
  have g := (rel_both sx sz a).1
  by_cases e : rel x y a=rel x z a
  · left
    intro i hi
    have h := (rel_both sx sy i).1
    have k := (rel_both sx sz i).1
    have := m i hi
    have z' : rel x y i=rel x z i := by omega
    unfold rel at z'
    rcases sx i with p|p <;> rw [p] at z' <;> omega
  · right
    intro i hi
    have h := (rel_both sx sy i).1
    have k := (rel_both sx sz i).1
    have := m i hi
    have z' : rel x y i= -rel x z i := by omega
    unfold rel at z'
    rcases sx i with p|p <;> rw [p] at z' <;> omega

private theorem small_weight (rs : List I) (x : Vec I) (m : ∀ i∈rs, x i=0) :
    weight x rs=0 := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    rw [weight,m _ List.mem_cons_self,ih (fun _ h => m _ (List.mem_cons_of_mem _ h))]
    rfl


private theorem zero_corner (s : Signs A) (len : A.length=4) (l : rs.length=4)
    (zero : minor A rs=0) (sx : Sign x) :
    (minor (x::A) (j::rs)).natAbs ≤ 32 := by
  apply Nat.le_of_not_gt
  intro big
  obtain _|⟨a,rs⟩ := rs
  · simp at l
  obtain _|⟨b,rs⟩ := rs
  · simp at l
  obtain _|⟨c,rs⟩ := rs
  · simp at l
  obtain _|⟨d,rs⟩ := rs
  · simp at l
  have emp : rs=[] := by simpa using l
  subst rs
  let t := fun y : Vec I => tag (rel x y a) (rel x y b) (rel x y c)
  have n := minor_unique (show minor (x::A) [j,a,b,c,d] ≠ 0 from
    Int.natAbs_ne_zero.mp (by omega))
  have full : Signs (x::A) := List.forall_mem_cons.mpr ⟨sx,s⟩
  have nd : (A.map t).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_cons.mp n).2
    intro y z hy hz ne eq
    have ry := rel_tag sx (s y hy) (sign_four s len l zero hy x big)
    have rz := rel_tag sx (s z hz) (sign_four s len l zero hz x big)
    have same : ∀ i∈[a,b,c,d], (rel x y a=rel x y i ↔ rel x z a=rel x z i) := by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      change t y=t z at eq
      rcases hi with rfl|rfl|rfl|rfl
      · simp
      · rw [← ry.1,← rz.1]
        exact iff_of_eq (congrArg (fun k => k=0) eq)
      · rw [← ry.2.1,← rz.2.1]
        exact iff_of_eq (congrArg (fun k => k=1) eq)
      · rw [← ry.2.2,← rz.2.2]
        exact iff_of_eq (congrArg (fun k => k=2) eq)
    apply Nat.not_le_of_gt big
    apply close_by full (by simp [len]) rfl (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hz) ne
    have uy := s y hy j
    have uz := s z hz j
    rcases rel_same sx (s y hy) (s z hz) same with pos|neg
    · left
      have e := small_weight [a,b,c,d] (fun i => y i-z i)
        (fun i hi => by rw [pos _ hi,Int.sub_self])
      rw [weight,e]
      omega
    · right
      have e := small_weight [a,b,c,d] (fun i => y i+z i)
        (fun i hi => by rw [neg _ hi]; omega)
      rw [weight,e]
      omega
  have sub : A.map t ⊆ List.range 3 := by
    intro i hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
    apply List.mem_range.mpr
    unfold t tag
    split
    · decide
    split <;> decide
  have z := nd.length_le_of_subset sub
  simp [len] at z

theorem sign_corner (s : Signs A) (len : A.length=4) (l : rs.length=4)
    (cap : ∀ i, (x i).natAbs ≤ 3) (hit : (x j).natAbs ≤ 1) :
    (minor (x::A) (j::rs)).natAbs ≤ 128 := by
  classical
  by_cases zero : minor A rs=0
  · have bound := sign_col [] A (j::rs) 32 (fun _ sx => zero_corner s len l zero sx) cap
    exact Nat.le_trans bound (by decide)
  have wide : 8≤(minor A rs).natAbs := by
    obtain ⟨n,hn⟩ := divisible_four s len rs
    omega
  by_cases non : minor (x::A) (j::rs)=0
  · simp [non]
  have away := (List.nodup_cons.mp (row_nd non)).1
  have pert (a : Int) (small : a.natAbs≤2) :
      (minor (x::A) (j::rs)+a*minor A rs).natAbs ≤ 144 := by
    let y := fun i => if i=j then x j+a else x i
    have sm : ∀ i, (y i).natAbs≤3 := by
      intro i
      unfold y
      split
      · omega
      exact cap i
    have bound := sign_col [] A (j::rs) 48 (fun z sz => by
      have est := signs_small (A:=z::A) (rs:=j::rs)
        (List.forall_mem_cons.mpr ⟨sz,s⟩) (by simp [len,l])
      rw [List.length_cons,len,show cube 5=48 by decide] at est
      exact est) sm
    have eq : ext y (fun t => minor A (j::t)) rs =
        ext x (fun t => minor A (j::t)) rs := by
      have ext_same : ∀ (r : List I) (m : Form I), j∉r → ext y m r = ext x m r := by
        intro r
        induction r with
        | nil => intros; rfl
        | cons i r ih =>
          intro m hh
          simp only [List.mem_cons,not_or] at hh
          rw [ext,ext,ih _ hh.2,show y i=x i from ite_eq_right (Ne.symm hh.1)]
      exact ext_same _ _ away
    simp only [List.nil_append,minor,ext,eq,show y j=x j+a from ite_eq_left rfl] at bound
    rw [minor,ext,show x j*minor A rs - ext x (fun t => minor A (j::t)) rs+a*minor A rs =
      (x j+a)*minor A rs - ext x (fun t => minor A (j::t)) rs by grind only]
    exact bound
  have pos := pert 2 (by decide)
  have neg := pert (-2) (by decide)
  omega

end Breakpoint.Sharper
