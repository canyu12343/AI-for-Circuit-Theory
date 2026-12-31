import CyclicTightBox

/-!
A Laplace expansion in the row direction and the determinant
recursion for rows with a single exceptional coordinate.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
variable {I J : Type}

private theorem commute (x : Vec I) (y : Vec J) (rs : List I) (cs : List J)
    (m : List I → Form J) :
    ext x (fun s => ext y (m s) cs) rs =
      ext y (fun t => ext x (fun s => m s t) rs) cs := by
  induction rs generalizing m with
  | nil =>
    simp only [ext]
    exact (ext_null y _ (fun _ => rfl) _).symm
  | cons i rs ih =>
    simp only [ext]
    rw [ext_linear,ih (fun s => m (i::s))]

theorem expand_row (A : List (Vec I)) (i : I) (rs : List I) :
    minor A (i::rs) = ext (fun x => x i) (fun B => minor B rs) A := by
  induction A generalizing rs with
  | nil => rfl
  | cons x A ih =>
    simp only [minor,ext,ih]
    rw [commute x (fun y : Vec I => y i) rs A (fun s B => minor B s)]

theorem transpose (A : List (Vec I)) (rs : List I) :
    minor A rs = minor (rs.map (fun i x => x i)) A := by
  induction rs generalizing A with
  | nil => cases A <;> rfl
  | cons i rs ih =>
    rw [expand_row,List.map_cons,minor]
    simp only [ih]

theorem row_perm {A : List (Vec I)} {r t : List I} (p : r.Perm t) :
    (minor A r).natAbs = (minor A t).natAbs := by
  rw [transpose A r,transpose A t]
  exact abs_perm (p.map _)

theorem row_nd {A : List (Vec I)} {r : List I} (n : minor A r ≠ 0) : r.Nodup := by
  rw [transpose] at n
  have z : (r.map (fun i (x : Vec I) => x i)).Nodup := minor_unique n
  unfold List.Nodup at z ⊢
  rw [List.pairwise_map] at z
  exact List.Pairwise.imp (S:=fun a b => a ≠ b) (fun eq he => eq (congrArg (fun i (x : Vec I) => x i) he)) z

theorem first_zero (x : Vec I) (r : List I) (m : Form I) (z : ∀ i∈r, x i=0) :
    ext x m r = 0 := by
  induction r generalizing m with
  | nil => rfl
  | cons i r ih =>
    rw [ext,z _ List.mem_cons_self,ih _ (fun j hj => z _ (List.mem_cons_of_mem _ hj))]
    simp

def amount : Nat → Nat → Nat
  | 0,t => shortCube t
  | m+1,t => amount m (t+1) + amount m t

def spike (n : Nat) := amount n 0

theorem spike_mono {m n : Nat} (le : m≤n) : spike m ≤ spike n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    unfold spike
    rw [amount]
    exact Nat.le_add_left _ _

theorem spike_values : [spike 0,spike 1,spike 2,spike 3,spike 4,spike 5] =
    [1,2,5,14,49,194] := by decide

def Regular (w : I → Nat) (C : List I) (x : Vec I) :=
  ∀ i∈C, (x i).natAbs ≤ w i

def Exceptional (w : I → Nat) (C : List I) (x : Vec I) :=
  (∀ i∈C, (x i).natAbs ≤ 2*w i) ∧
  ∀ i∈C, ∀ j∈C, w i < (x i).natAbs → w j < (x j).natAbs → i=j

variable {w : I → Nat} {C : List I} {A B : List (Vec I)}

theorem Regular.restrict {x : Vec I} {D : List I} (h : Regular w C x)
    (sub : D⊆C) : Regular w D x := fun _ hi => h _ (sub hi)

theorem Exceptional.restrict {x : Vec I} {D : List I} (h : Exceptional w C x)
    (sub : D⊆C) : Exceptional w D x :=
  ⟨fun _ hi => h.1 _ (sub hi),fun _ hi _ hj => h.2 _ (sub hi) _ (sub hj)⟩

theorem regular_bound (pos : ∀ i∈C, 0 < w i)
    (ok : ∀ x∈B, Regular w C x) (len : C.length=B.length) :
    (minor B C).natAbs ≤ shortCube B.length * (C.map w).prod := by
  let D : List (Col {x // x∈B}) := C.map (fun i => (fun x => x.val i,w i))
  have h : cubeCols D := by
    intro x m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact ⟨pos _ hi,fun y => ok _ y.property _ hi⟩
  have u := short_minor h (show B.attach.length=D.length by simp [D,len])
  rw [transpose B C]
  have eq : minor (C.map (fun i x => x i)) B =
      minor (D.map Prod.fst) B.attach := by
    have p := minor_map (@Subtype.val _ (fun x => x ∈ B)) (C.map (fun i x => x i)) B.attach
    have as : B.attach.map Subtype.val = B := (List.attach_map_val (f:=id)).trans (List.map_id _)
    rw [as] at p
    simpa only [D,List.map_map,Function.comp_def] using p
  rw [eq]
  simpa only [D,product,List.length_map,List.map_map,Function.comp_def,len] using u


private theorem peel {x : Vec I} (ex : Exceptional w C x)
    {j : I} (m : j∈C) (big : w j < (x j).natAbs) :
    ∃ y : Vec I, Regular w C (fun i => x i - y i) ∧
      (y j).natAbs=w j ∧ ∀ i, j≠i → y i=0 := by
  classical
  let y : Vec I := fun i => if j=i then (if x j < 0 then -(w j:Int) else w j) else 0
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i hi
    by_cases e : j=i
    · subst i
      have z := ex.1 _ m
      simp only [y,ite_eq_left rfl]
      split <;> omega
    · simp only [y,ite_eq_right e,Int.sub_zero]
      exact Nat.le_of_not_gt (fun bad => e (ex.2 _ m _ hi big bad))
  · simp only [y,ite_eq_left rfl]
    split <;> omega
  · intro i ne
    exact ite_eq_right ne

theorem amount_bound (pos : ∀ i∈C, 0 < w i)
    (ex : ∀ x∈A, Exceptional w C x) (ok : ∀ x∈B, Regular w C x)
    (len : C.length=A.length+B.length) :
    (minor (A++B) C).natAbs ≤ amount A.length B.length * (C.map w).prod := by
  classical
  induction A generalizing C B with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,List.nil_append,amount] at *
    exact regular_bound pos ok len
  | cons x A ih =>
    simp only [List.cons_append,List.length_cons,amount,Nat.add_mul] at *
    have rest : ∀ y∈A, Exceptional w C y := fun _ hy => ex _ (List.mem_cons_of_mem _ hy)
    have easy : ∀ z, Regular w C z →
        (minor (z :: (A++B)) C).natAbs ≤ amount A.length (B.length+1) * (C.map w).prod := by
      intro z hz
      rw [abs_perm (List.perm_middle (a:=z) (l₁:=A) (l₂:=B)).symm]
      apply ih (B:=z::B) pos rest
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact hz
        · exact ok y m
      · simp only [List.length_cons]
        omega
    by_cases reg : Regular w C x
    · exact Nat.le_trans (easy x reg) (Nat.le_add_right _ _)
    by_cases n : minor (x::(A++B)) C = 0
    · simp [n]
    have nd := row_nd n
    have z : ∃ j∈C, w j < (x j).natAbs := by
      apply Classical.byContradiction
      exact fun no => reg (fun t h => Nat.le_of_not_gt (fun bad => no ⟨t,h,bad⟩))
    obtain ⟨j,m,big⟩ := z
    obtain ⟨y,hy,hj,zero⟩ := peel (ex x List.mem_cons_self) m big
    have a := easy _ hy
    have b : (minor (y::(A++B)) C).natAbs ≤ amount A.length B.length * (C.map w).prod := by
      obtain ⟨C₁,C₂,rfl⟩ := List.mem_iff_append.mp m
      have p := List.perm_middle (a:=j) (l₁:=C₁) (l₂:=C₂)
      have sub : C₁++C₂ ⊆ C₁++j::C₂ :=
        fun _ hi => p.symm.subset (List.mem_cons_of_mem _ hi)
      have away := (List.nodup_cons.mp (p.nodup_iff.mp nd)).1
      have z : ∀ i∈C₁++C₂, y i=0 := fun i hi => zero i (fun eq => away (eq.symm ▸ hi))
      rw [row_perm p,minor,ext,first_zero _ _ _ z,Int.sub_zero,Int.natAbs_mul,hj]
      have e := p.length_eq
      simp only [List.length_cons] at e
      have h := ih (C:=C₁++C₂) (B:=B) (fun _ hi => pos _ (sub hi))
        (fun _ hi => (rest _ hi).restrict sub) (fun _ hi => (ok _ hi).restrict sub) (by omega)
      apply Nat.le_trans (Nat.mul_le_mul_left _ h)
      simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons]
      exact Nat.le_of_eq (by ac_rfl)
    have diff := minor_sub [] (A++B) x y C
    simp only [List.nil_append] at diff
    rw [diff] at a
    exact Nat.le_trans (by
      have u := Int.natAbs_add_le (minor (x::(A++B)) C - minor (y::(A++B)) C)
        (minor (y::(A++B)) C)
      rw [Int.sub_add_cancel] at u
      exact u) (Nat.add_le_add a b)


def packed (b : Vec I) (L : Nat) (A : List (Vec I)) : List (Col I) :=
  (b,L)::A.map (fun x => (x,1))

theorem packed_bound {b : Vec I} {L : Nat} (pos : 0<L)
    (ex : ∀ i, Exceptional Prod.snd (packed b L A) (fun t => t.1 i))
    (len : C.length = A.length+1) :
    (minor (b::A) C).natAbs ≤ L * spike (A.length+1) := by
  let D := packed b L A
  let E := C.map (fun i (t : Col I) => t.1 i)
  have h : ∀ t∈D, 0<t.2 := by
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact pos
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact Nat.zero_lt_one
  have p : (D.map Prod.snd).prod=L := by
    have u : ((A.map (fun x => (x,(1:Nat)))).map Prod.snd).prod=1 := by
      clear ex len h D
      induction A with
      | nil => rfl
      | cons x A ih =>
        simp only [List.map_cons,List.prod_cons,Nat.one_mul]
        exact ih
    change L * ((A.map (fun x => (x,(1:Nat)))).map Prod.snd).prod=L
    rw [u,Nat.mul_one]
  have e : (minor (E++[]) D).natAbs ≤ amount E.length ([] : List (Vec (Col I))).length *
      (D.map Prod.snd).prod := by
    apply amount_bound (w:=Prod.snd) h
    · intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact ex i
    · simp
    · simp [D,packed,E,len]
  have m := minor_map Prod.fst (C.map (fun i (x : Vec I) => x i)) D
  have d : D.map Prod.fst=b::A := by simp [D,packed,Function.comp_def]
  rw [d,List.map_map] at m
  rw [transpose,m]
  simp only [List.append_nil,p,E,List.length_map,List.length_nil,len] at e
  rw [Nat.mul_comm]
  exact e

end Breakpoint.Sharper
