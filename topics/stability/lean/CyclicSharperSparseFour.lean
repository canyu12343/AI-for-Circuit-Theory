import CyclicSharperInterior

/-!
In rank four a sparse first row has at least two zero auxiliary
entries. Either both columns agree modulo three or one of them
gives the 117 estimate in every cofactor of the sparse expansion.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {I : Type} {rs : List I} {j : I} {x b c : Vec I} {A B : List (Vec I)} {L N : Nat}

private def units (A : List (Vec I)) := A.map (fun x => (x,(1:Nat)))

private theorem units_good (sm : ∀ y∈A, ∀ i, -1≤y i ∧ y i≤2) : boxCols (units A) := by
  intro t ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.zero_lt_one,sm _ hy⟩

private theorem units_product (A : List (Vec I)) : product (units A) = 1 := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    unfold product units at *
    simp only [List.map_cons,List.prod_cons,Nat.one_mul,ih]

private theorem units_minor (sx : ∀ i, -1≤x i ∧ x i≤2)
    (strict : ∃ i∈rs, 0≤x i ∧ x i≤1)
    (l : rs.length=4) (sm : ∀ y∈A, ∀ i, -1≤y i ∧ y i≤2) (len : A.length=3) :
    (minor (x::A) rs).natAbs ≤ 117 := by
  obtain ⟨i,hi,g⟩ := strict
  have t := interior_minor sx g hi l (units_good sm) (by simp [units,len])
  rw [units_product] at t
  simpa [units,Function.comp_def] using t

private theorem mixed_minor (sx : ∀ i, -1≤x i ∧ x i≤2)
    (strict : ∃ i∈rs, 0≤x i ∧ x i≤1)
    (l : rs.length=4) (sm : ∀ y∈A, ∀ i, -1≤y i ∧ y i≤2) (len : A.length=2)
    (pos : 0<L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int)) :
    (minor (b::x::A) rs).natAbs ≤ 117*L := by
  obtain ⟨i,hi,g⟩ := strict
  have h : boxCols ((b,L)::units A) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · exact ⟨pos,rhs⟩
    exact units_good sm _ m
  have t := interior_minor sx g hi l h (by simp [units,len])
  have p : product ((b,L)::units A) = L := by
    change L * product (units A)=L
    rw [units_product,Nat.mul_one]
  rw [p] at t
  rw [abs_perm (List.Perm.swap _ _ _)]
  simpa [units,Function.comp_def] using t

private theorem pivot_strict (len : B.length=4) (l : rs.length=4) (nd : B.Nodup)
    (sm : ∀ y∈B, ∀ i, -1≤y i ∧ y i≤2) (pos : 0<L)
    (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (budget : (b j).natAbs + weight (fun y : Vec I => y j) B * L ≤ 2*L)
    (mx : x∈B) (zero : x j=0) (strict : ∃ i∈rs, 0≤x i ∧ x i≤1) :
    (minor (b::B) (j::rs)).natAbs ≤ 234*L := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp mx
  have p : (u++x::v).Perm (x::(u++v)) := List.perm_middle
  let A := u++v
  have len' : A.length=3 := by
    have := p.length_eq
    change (u++x::v).length=(x::A).length at this
    rw [List.length_cons] at this
    omega
  have sub : A⊆u++x::v := fun _ h => p.symm.subset (List.mem_cons_of_mem _ h)
  have w := weight_mono (fun y : Vec I => y j) (List.nodup_cons.mp (p.nodup_iff.mp nd)).2 sub
  have w' := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right L w) _) budget
  have sx := sm _ (p.symm.subset List.mem_cons_self)
  have sa : ∀ y∈A, ∀ i, -1≤y i ∧ y i≤2 := fun y hy => sm _ (sub hy)
  have m := units_minor sx strict l sa len'
  have d : ∀ t, t.Sublist A → t.length+1=A.length → (minor (b::x::t) rs).natAbs ≤ 117*L :=
    fun _ ht lt => mixed_minor sx strict l (fun _ h => sa _ (ht.subset h))
      (by omega) pos rhs
  have bound := ext_sub (m:=fun t => minor (b::x::t) rs) (fun y : Vec I => y j) d
  rw [abs_perm (List.Perm.cons b p),expand_row,ext,ext,zero,Int.zero_mul,
      Int.zero_sub,Int.sub_neg]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ m) bound)
  have h := Nat.mul_le_mul_right 117 w'
  suffices e : (b j).natAbs*117+weight (fun y : Vec I => y j) A*(117*L) =
      ((b j).natAbs+weight (fun y : Vec I => y j) A*L)*117 from by rw [e]; unfold A; omega
  rw [Nat.add_mul]
  ac_rfl


private theorem count_small (j : I) (A : List (Vec I)) :
    A.length ≤ (A.filter (fun y => decide (y j=0))).length + weight (fun y => y j) A := by
  induction A with
  | nil => simp
  | cons y A ih =>
    rw [List.length_cons,weight,List.filter_cons]
    by_cases e : y j=0
    · simp only [e,decide_true,ite_true,List.length_cons]
      omega
    simp [e]
    omega

private theorem two_small (len : B.length=4) (nd : B.Nodup)
    (small : weight (fun y : Vec I => y j) B ≤ 2) :
    ∃ x∈B, ∃ y∈B, x≠y ∧ x j=0 ∧ y j=0 := by
  let f := fun y : Vec I => decide (y j=0)
  have m := count_small j B
  have l : 2 ≤ (B.filter f).length := by unfold f; omega
  have n : (B.filter f).Nodup := nd.filter _
  have sub : ∀ y∈B.filter f, y∈B ∧ y j=0 := by simp [f]
  generalize B.filter f = D at l n sub
  obtain _|⟨x,D⟩ := D
  · simp at l
  obtain _|⟨y,D⟩ := D
  · simp at l
  have hx := sub x List.mem_cons_self
  have hy := sub y (by simp)
  exact ⟨x,hx.1,y,hy.1,fun e => (List.nodup_cons.mp n).1 (by simp [e]),hx.2,hy.2⟩

private theorem mod_ext (x : Vec I) (rs : List I)
    (all : ∀ i∈rs, (3:Int)∣x i) (m : Form I) : (3:Int)∣ext x m rs := by
  induction rs generalizing m with
  | nil => simp [ext]
  | cons i rs ih =>
    rw [ext]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_left (all _ List.mem_cons_self))
      (ih (fun _ h => all _ (List.mem_cons_of_mem _ h)) _)

private theorem close_mod {y : Vec I} (hx : x∈A) (hy : y∈A) (ne : x≠y)
    (similar : ∀ i∈rs, (3:Int) ∣ x i-y i) :
    (3:Int)∣(minor A rs).natAbs := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have p : (a++x::b).Perm (x::(a++b)) := List.perm_middle
  have m := (List.mem_cons.mp (p.mem_iff.mp hy)).resolve_left (Ne.symm ne)
  have nil : minor (y::(a++b)) rs=0 := by
    exact Classical.byContradiction (fun n => (List.nodup_cons.mp (minor_unique n)).1 m)
  have z := minor_sub [] (a++b) x y rs
  simp only [List.nil_append,nil,Int.sub_zero] at z
  rw [abs_perm p,← z]
  apply Int.dvd_natAbs.mpr
  exact mod_ext _ _ similar _

theorem pivot_four (len : B.length=4) (l : rs.length=4) (nd : B.Nodup)
    (sm : ∀ y∈B, ∀ i, -1≤y i ∧ y i≤2) (pos : 0<L)
    (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (budget : (b j).natAbs + weight (fun y : Vec I => y j) B * L ≤ 2*L)
    (large : 234*L<N)
    (eq : (minor (b::B) (j::rs)).natAbs = N*(minor (c::B) (j::rs)).natAbs) :
    minor (c::B) (j::rs)=0 := by
  have low := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left _ _) budget) pos
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := two_small len nd low
  have easy (z) (m : z∈B) (zero : z j=0) (hit : ∃ i∈rs, 0≤z i ∧ z i≤1) :
      minor (c::B) (j::rs)=0 := by
    have d := pivot_strict len l nd sm pos rhs budget m zero hit
    apply Classical.byContradiction
    intro n
    have p := Nat.le_mul_of_pos_right N (Int.natAbs_pos.mpr n)
    omega
  by_cases xx : ∃ i∈rs, 0≤x i ∧ x i≤1
  · exact easy x hx ex xx
  by_cases yy : ∃ i∈rs, 0≤y i ∧ y i≤1
  · exact easy y hy ey yy
  have core : ∀ z∈B, (¬∃ i∈rs, 0≤z i ∧ z i≤1) → ∀ i∈rs, z i= -1 ∨ z i=2 := by
    intro z m no i hi
    have out : ¬(0≤z i ∧ z i≤1) := fun p => no ⟨_,hi,p⟩
    have := sm z m i
    omega
  have congr : ∀ i∈j::rs, (3:Int)∣ x i-y i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · rw [ex,ey,Int.sub_zero]
      exact Int.dvd_zero _
    have := core x hx xx i m
    have := core y hy yy i m
    omega
  have dvd := close_mod (List.mem_cons_of_mem c hx) (List.mem_cons_of_mem c hy) ne congr
  have d := sparse_bound (l.trans len.symm) sm pos rhs budget
  rw [len,show box 4=135 by decide] at d
  apply Classical.byContradiction
  intro n
  have k : 3 ≤ (minor (c::B) (j::rs)).natAbs := by
    have := Int.natAbs_ne_zero.mpr n
    omega
  have v := Nat.mul_le_mul_left N k
  omega


theorem sparse_solve (len : A.length ≤ 4) (small : ∀ x∈A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (pos : 0 < L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (j : I) (hit : ∃ x∈A, x j ≠ 0)
    (budget : (b j).natAbs + weight (fun x : Vec I => x j) A * L ≤ 2*L)
    (large : 234*L < N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box 4 ∧ Span A (fun i => q*c i) := by
  obtain ⟨B,rs,sub,l,non,ann⟩ := choose_first A j hit
  let rows := j::rs
  have nd := minor_unique non
  have u := Nat.le_trans (nd.length_le_of_subset sub) len
  have sm : ∀ x∈B, ∀ i, -1 ≤ x i ∧ x i ≤ 2 := fun x hx => small x (sub hx)
  have w := weight_mono (fun x : Vec I => x j) nd sub
  have bd := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right L w) _) budget
  refine ⟨minor B rows,non,Nat.le_trans (Tight.minor_bound sm l) (box_mono u),?_⟩
  have z : ∀ i, minor (c::B) (i::rows) = 0 := by
    intro i
    have f := sol.kills (ann i)
    rw [minor,ext_first] at f
    have e : (N:Int)*minor (c::B) (i::j::rs) = minor (b::B) (i::j::rs) := by
      rw [minor,minor]
      omega
    have eq := congrArg Int.natAbs e.symm
    rw [Int.natAbs_mul,Int.natAbs_natCast,row_perm (List.Perm.swap j i rs),
      row_perm (A:=c::B) (List.Perm.swap j i rs)] at eq
    have goal : minor (c::B) (j::i::rs) = 0 := by
      by_cases n : B.length=4
      · exact pivot_four n (rs:=i::rs) (l.trans n) nd sm pos rhs bd large eq
      have d := sparse_bound (rs:=i::rs) l sm pos rhs bd
      have h := Nat.le_trans d (Nat.mul_le_mul_left L (Nat.mul_le_mul_left 2
        (box_mono (show B.length≤3 by omega))))
      rw [show box 3=27 by decide] at h
      apply Classical.byContradiction
      intro nz
      have := Nat.le_mul_of_pos_right N (Int.natAbs_pos.mpr nz)
      omega
    apply Int.natAbs_eq_zero.mp
    rw [row_perm (List.Perm.swap j i rs),goal]
    rfl
  have p := ext_span (m:=fun i t => minor B (i::t)) (minor_span sub) c rows
  have e : (fun i => minor B rows*c i) = (fun i => ext c (fun t => minor B (i::t)) rows) := by
    funext i
    have w := z i
    rw [minor,ext] at w
    rw [Int.mul_comm]
    omega
  rw [e]
  exact p



end Breakpoint.Sharper
