import DiGates

namespace Fixed.Quad
open Ratios Build Low
open Single (ss dot)

variable {u v a b i j k p r : Nat} {x y : Int} {t : List Nat}

def Separated (t : List Nat) : Prop :=
  t.Pairwise (fun i j => i+3≤j ∨ j+3≤i)

theorem Separated.far (h : Separated t) : Far t :=
  List.Pairwise.imp (by intros; omega) h

theorem Local.Power.digit (h : Local.Power i x) :
    ∃ s : Bool, (if s then dot i else -dot i)=x := by
  rcases h with rfl|rfl
  · exact ⟨true,rfl⟩
  exact ⟨false,rfl⟩

theorem Local.Placed.digits (h : Local.Placed a u x) :
    ∃ s t : Bool, ss [(s,a),(t,a+u)]=x := by
  obtain ⟨_,⟨p,l,g,f,rfl⟩,rfl⟩ := h
  obtain ⟨s,q⟩ := (f.pow a).digit
  obtain ⟨t,w⟩ := (g.scale a).digit
  refine ⟨s,t,?_⟩
  rw [Single.Digits.ss_cons,Single.Digits.ss_cons,q,w,Int.mul_add]
  change _+(_+0)=_
  omega

theorem Source.few (h : Source u x) : Few x 2 := by
  obtain ⟨w,m,d⟩ := h
  have j : Local.Placed 0 u w := ⟨w,m,by rw [Int.pow_zero,Int.one_mul]⟩
  obtain ⟨s,t,e⟩ := j.digits
  exact ⟨_,rfl,by rw [e];exact d⟩

theorem anchor_excludes_source (h : Separated t) (len : t.length=4) :
    ¬Source u (binary t) := by
  intro m
  have := m.few.enough h.far (Dyadic.same _)
  omega

private theorem plus_of_pair (x : Int) (a u : Nat) (s t : Bool)
    (e : ss [(s,a),(t,a+u)]=x) (hs : s=true) (ht : t=true) :
    Dyadic x (1+2^u) := by
  refine ⟨Shift.one,⟨true,a⟩,?_⟩
  rw [Shift.value_one,Int.one_mul]
  simp only [Shift.weight,ite_true,←e,hs,ht,ss,dot,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,Int.pow_add,
    Int.mul_add,Int.mul_one]

theorem anchor_exact (h : Separated t) (len : t.length=4) (l : Source u x)
    (r : Source v y) (g : Gate x y (binary t)) :
    (∃ i j, [i,i+u,j,j+v].Perm t ∧ 2<u ∧ 2<v) ∧
    Dyadic x (1+2^u) ∧ Dyadic y (1+2^v) := by
  obtain ⟨X,hX,wX⟩ := l
  obtain ⟨Y,hY,wY⟩ := r
  obtain ⟨i,j,k,e⟩ := (g.transfer wX wY (Dyadic.same _)).scalePos
  let a := i.n
  let b := j.n
  have hx : Local.Placed a u (i.weight*X) := hX.put i
  have hy : Local.Placed b v (j.weight*Y) := hY.put j
  obtain ⟨B,C,w⟩ := hx.digits
  obtain ⟨P,Q,w'⟩ := hy.digits
  rw [←w,←w',←sum_append,←binary_shift] at e
  have m := Single.rigid_two (h.far.translate k) e (by simp [len])
  have n : [a,a+u,b,b+v].Perm (t.map (·+k)) := by
    simpa [List.map_map,Function.comp_def] using m.map Prod.snd
  have aa : k≤a := by
    obtain ⟨_,_,e⟩ := List.mem_map.mp (n.subset (a:=a) (by simp))
    omega
  have bb : k≤b := by
    obtain ⟨_,_,e⟩ := List.mem_map.mp (n.subset (a:=b) (by simp))
    omega
  have sub : [a-k,a-k+u,b-k,b-k+v].Perm t := by
    have s := n.map (fun x => x-k)
    simpa [List.map_map,Function.comp_def,show a+u-k=a-k+u by omega,
      show b+v-k=b-k+v by omega] using s
  have pair := sub.symm.pairwise h (fun h => h.symm)
  have hu : a-k+3≤a-k+u ∨ a-k+u+3≤a-k :=
    (List.pairwise_cons.mp pair).1 _ (by simp)
  have hv : b-k+3≤b-k+v ∨ b-k+v+3≤b-k :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).2).1 _
      (by simp)
  have pos : ∀ w0 ∈ [(B,a),(C,a+u),(P,b),(Q,b+v)], w0.1=true := by
    intro w0 mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (m.subset mem)
    rfl
  refine ⟨⟨a-k,b-k,sub,by omega,by omega⟩,?_,?_⟩
  · apply (wX.thenEq (Dyadic.byRight i)).thenEq
    exact plus_of_pair _ _ _ _ _ w (pos (B,a) (by simp)) (pos (C,a+u) (by simp))
  apply (wY.thenEq (Dyadic.byRight j)).thenEq
  exact plus_of_pair _ _ _ _ _ w' (pos (P,b) (by simp)) (pos (Q,b+v) (by simp))

theorem anchor_gaps (h : Separated t) (len : t.length=4) (l : Source u x)
    (r : Source v y) (g : Gate x y (binary t)) :
    ∃ i j, [i,i+u,j,j+v].Perm t ∧ 2<u ∧ 2<v :=
  (anchor_exact h len l r g).1

def Anchor (i j p : Nat) : Int := (1+2^i)+2^p*(1+2^j)

theorem anchor_support : Anchor i j p = binary [0,i,p,p+j] := by
  simp only [Anchor,binary_cons,binary_nil,Int.pow_zero,Int.add_zero,Int.pow_add,
    Int.mul_add,Int.mul_one]
  omega

theorem anchor_apart (hi : 2<i) (hj : 2<j) (hp : i+3≤p) :
    Separated [0,i,p,p+j] := by
  simp [Separated,List.pairwise_cons]
  omega

def Chord (i j p u : Nat) : Prop :=
  u=i ∨ u=j ∨ u=p ∨ u=p+j ∨ i+u=p ∨ i+u=p+j

theorem chord_limit (hp : i≤p) (h : Chord i j p u) : u≤p+j := by
  unfold Chord at h
  omega

private theorem chord_of_mem (a : Nat) (hu : 2<u) (hp : i+3≤p)
    (l : a∈[0,i,p,p+j]) (r : a+u∈[0,i,p,p+j]) : Chord i j p u := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l r
  unfold Chord
  omega

structure AnchorResult (i j p u v : Nat) : Prop where
  active : 2<u ∧ 2<v
  partition : ∃ a b, [a,a+u,b,b+v].Perm [0,i,p,p+j]
  left : Chord i j p u
  right : Chord i j p v
  bound : u≤p+j ∧ v≤p+j

theorem anchor_gate (hi : 2<i) (hj : 2<j) (hp : i+3≤p)
    (l : Source u x) (r : Source v y) (g : Gate x y (Anchor i j p)) :
    AnchorResult i j p u v := by
  rw [anchor_support] at g
  obtain ⟨a,b,m,hu,hv⟩ := anchor_gaps (anchor_apart hi hj hp) rfl l r g
  have s := chord_of_mem a hu hp (m.subset (by simp)) (m.subset (by simp))
  have q := chord_of_mem b hv hp (m.subset (by simp)) (m.subset (by simp))
  have ip : i≤p := by omega
  exact ⟨⟨hu,hv⟩,⟨a,b,m⟩,s,q,chord_limit ip s,chord_limit ip q⟩

private theorem dyadic_odd (hx : x%2=1) (hy : y%2=1) (v : Dyadic x y) :
    x=y ∨ x= -y := by
  obtain ⟨s,t,e⟩ := v
  have q (a b : Int) (u : a%2=1) (w : b%2=1) (f : 2^s.n*a=2^t.n*b) : a=b := by
    have eq := Local.tie2 (a:=s.n) (b:=t.n) u (show (-b)%2=1 by omega)
      (by rw [Int.mul_neg];omega)
    omega
  by_cases i : s.sign=true <;> by_cases j : t.sign=true <;>
    simp [Shift.weight,i,j,Int.neg_mul] at e
  · exact .inl (q x y hx hy e)
  · exact .inr (q x (-y) hx (by omega) (by rw [Int.mul_neg];omega))
  · exact .inr (q x (-y) hx (by omega) (by rw [Int.mul_neg];omega))
  exact .inl (q x y hx hy e)

theorem first_plus (hu : 2<u) (h : EqAt u r 1 1 x) (z : Dyadic x (1+2^u)) :
    r=0 ∧ x=1+2^u := by
  have hr := (first_size hu h).1
  have even : (2:Int) ∣ 2^u := Local.Power.dvd (i:=u) (j:=1) (.inl rfl) (by omega)
  unfold EqAt at h
  rw [Int.mul_one,hr,Int.pow_zero,Int.one_mul] at h
  have := dyadic_odd (by omega) (by omega) z
  have := Local.pos u
  omega

theorem anchor_values (hi : 2<i) (hj : 2<j) (hp : i+3≤p)
    (l : EqAt u a 1 1 x) (r : EqAt v b 1 1 y) (g : Gate x y (Anchor i j p)) :
    a=0 ∧ b=0 ∧ x=1+2^u ∧ y=1+2^v := by
  rw [anchor_support] at g
  obtain ⟨⟨_,_,_,hu,hv⟩,dx,dy⟩ :=
    anchor_exact (anchor_apart hi hj hp) rfl (source_eq l) (source_eq r) g
  have := first_plus hu l dx
  have := first_plus hv r dy
  omega

end Fixed.Quad
