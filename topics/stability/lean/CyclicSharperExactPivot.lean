import CyclicSharperFaces

/-!
The two surviving interior entries give a sharp sparse pivot
bound for the full family of rate conditions.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

namespace Exact
variable {I : Type} {rs : List I} {j : I} {x y z t b c : Vec I}
    {A B : List (Vec I)} {L N : Nat}

def UnitBox (x : Vec I) := ∀ i, -1≤x i ∧ x i≤2
def Inside (rs : List I) (x : Vec I) := ∃ i∈rs, 0≤x i ∧ x i≤1

private theorem one_case (l : rs.length=4) (sx : UnitBox x)
    (sz : UnitBox z) (st : UnitBox t) (hx : Inside rs x)
    (pos : 0<L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int)) :
    (minor [b,x,z,t] rs).natAbs ≤ 117*L := by
  obtain ⟨a,ha,strict⟩ := hx
  have h : boxCols [(b,L),(z,1),(t,1)] := by
    intro w m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨pos,rhs⟩
    · exact ⟨Nat.zero_lt_one,sz⟩
    exact ⟨Nat.zero_lt_one,st⟩
  have u := interior_minor sx strict ha l h rfl
  rw [abs_perm (List.Perm.swap _ _ _)]
  simpa [product] using u

private theorem both_case (l : rs.length=4)
    (sx : UnitBox x) (sy : UnitBox y) (sz : UnitBox z) (st : UnitBox t)
    (hx : Inside rs x) (hy : Inside rs y)
    (pos : 0<L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (zero : x j=0) (lite : (y j).natAbs≤1)
    (budget : (b j).natAbs + weight (fun v : Vec I => v j) [x,y,z,t] * L ≤ 2*L) :
    (minor [b,x,y,z,t] (j::rs)).natAbs ≤ 222*L := by
  have d : (minor [x,y,z,t] rs).natAbs ≤ 105 := by
    have p : [x,y,z,t].Perm [t,x,y,z] := List.perm_middle (l₁:=[x,y,z]) (l₂:=[])
    rw [abs_perm p]
    exact TwoMark.two_interior (L:=1) l st sx sy sz hx hy
  have e := one_case l sx sz st hx pos rhs
  have f := TwoMark.two_interior l rhs sx sy st hx hy
  have g := TwoMark.two_interior l rhs sx sy sz hx hy
  let u := b j * minor [x,y,z,t] rs
  let v := y j * minor [b,x,z,t] rs
  let w := z j * minor [b,x,y,t] rs
  let m := t j * minor [b,x,y,z] rs
  have eq : minor [b,x,y,z,t] (j::rs)=u+(v-(w-m)) := by
    rw [expand_row]
    simp only [ext,zero,Int.zero_mul,Int.sub_zero,Int.zero_sub,Int.sub_neg,u,v,w,m]
  have eu : u.natAbs≤(b j).natAbs*105 := by
    unfold u
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ d
  have ev : v.natAbs≤(y j).natAbs*L*117 := by
    unfold v
    rw [Int.natAbs_mul,Nat.mul_assoc,Nat.mul_comm L]
    exact Nat.mul_le_mul_left _ e
  have ew : w.natAbs≤(z j).natAbs*L*105 := by
    unfold w
    rw [Int.natAbs_mul,Nat.mul_assoc,Nat.mul_comm L]
    exact Nat.mul_le_mul_left _ f
  have em : m.natAbs≤(t j).natAbs*L*105 := by
    unfold m
    rw [Int.natAbs_mul,Nat.mul_assoc,Nat.mul_comm L]
    exact Nat.mul_le_mul_left _ g
  simp only [weight,zero,Int.natAbs_zero,Nat.add_zero,Nat.zero_add,Nat.add_mul] at budget
  have a := Nat.mul_le_mul_right L lite
  rw [Nat.one_mul] at a
  rw [eq]
  have := Int.natAbs_add_le u (v-(w-m))
  have := Int.natAbs_sub_le v (w-m)
  have := Int.natAbs_sub_le w m
  omega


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


private theorem triple_mod (hx : x∈A) (hy : y∈A) (hz : z∈A) (ne : x≠y) (ne' : x≠z)
    (similar : ∀ i∈rs, (3:Int) ∣ x i+y i+z i) :
    (3:Int)∣(minor A rs).natAbs := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have p : (a++x::b).Perm (x::(a++b)) := List.perm_middle
  have van (v : Vec I) (m : v∈a++x::b) (n : x≠v) : minor (v::(a++b)) rs=0 := by
    have hit := (List.mem_cons.mp (p.mem_iff.mp m)).resolve_left (Ne.symm n)
    exact Classical.byContradiction (fun k => (List.nodup_cons.mp (minor_unique k)).1 hit)
  have eq := minor_add [] (a++b) (fun i => x i+y i) z rs
  rw [minor_add [] (a++b) x y rs] at eq
  simp only [List.nil_append,van y hy ne,van z hz ne',Int.add_zero] at eq
  rw [abs_perm p,← eq]
  apply Int.dvd_natAbs.mpr
  exact mod_ext _ _ similar _

private theorem outer {i : I} (sx : UnitBox x) (no : ¬Inside rs x) (hi : i∈rs) :
    x i= -1 ∨ x i=2 := by
  have := sx i
  have out : ¬(0≤x i ∧ x i≤1) := fun p => no ⟨_,hi,p⟩
  omega

private theorem no_pair (sm : ∀ y∈B, UnitBox y)
    (safe : ¬(3:Int)∣(minor (c::B) (j::rs)).natAbs)
    (hx : x∈B) (hy : y∈B) (ne : x≠y)
    (a : ¬Inside rs x) (b : ¬Inside rs y) :
    ¬(3:Int)∣x j-y j := by
  intro e
  apply safe
  apply close_mod (List.mem_cons_of_mem c hx) (List.mem_cons_of_mem c hy) ne
  intro i hi
  rcases List.mem_cons.mp hi with rfl|m
  · exact e
  have := outer (sm x hx) a m
  have := outer (sm y hy) b m
  omega

private theorem second (sm : ∀ y∈B, UnitBox y)
    (safe : ¬(3:Int)∣(minor (c::B) (j::rs)).natAbs)
    (hy : y∈B) (hz : z∈B) (ht : t∈B)
    (yz : y≠z) (yt : y≠t) (zt : z≠t)
    (w : (y j).natAbs+(z j).natAbs+(t j).natAbs≤2) :
    (Inside rs y ∧ (y j).natAbs≤1) ∨ (Inside rs z ∧ (z j).natAbs≤1) ∨
    (Inside rs t ∧ (t j).natAbs≤1) := by
  apply Classical.byContradiction
  intro no
  have y0 : (y j).natAbs≤1 → ¬Inside rs y := fun h g => no (.inl ⟨g,h⟩)
  have z0 : (z j).natAbs≤1 → ¬Inside rs z := fun h g => no (.inr (.inl ⟨g,h⟩))
  have t0 : (t j).natAbs≤1 → ¬Inside rs t := fun h g => no (.inr (.inr ⟨g,h⟩))
  by_cases y1 : (y j).natAbs≤1
  · by_cases z1 : (z j).natAbs≤1
    · by_cases t1 : (t j).natAbs≤1
      · have p := no_pair sm safe hy hz yz (y0 y1) (z0 z1)
        have q := no_pair sm safe hy ht yt (y0 y1) (t0 t1)
        have r := no_pair sm safe hz ht zt (z0 z1) (t0 t1)
        apply safe
        apply triple_mod (List.mem_cons_of_mem c hy) (List.mem_cons_of_mem c hz)
          (List.mem_cons_of_mem c ht) yz yt
        intro i hi
        rcases List.mem_cons.mp hi with rfl|m
        · have u : y i= -1 ∨ y i=0 ∨ y i=1 := by omega
          have v : z i= -1 ∨ z i=0 ∨ z i=1 := by omega
          have w : t i= -1 ∨ t i=0 ∨ t i=1 := by omega
          rcases u with u|u|u <;> rcases v with v|v|v <;> rcases w with w|w|w <;> omega
        have := outer (sm _ hy) (y0 y1) m
        have := outer (sm _ hz) (z0 z1) m
        have := outer (sm _ ht) (t0 t1) m
        omega
      exact no_pair sm safe hy hz yz (y0 y1) (z0 z1) (by omega)
    exact no_pair sm safe hy ht yt (y0 y1) (t0 (by omega)) (by omega)
  exact no_pair sm safe hz ht zt (z0 (by omega)) (t0 (by omega)) (by omega)


private theorem exact_pivot (len : B.length=4) (l : rs.length=4) (nd : B.Nodup)
    (sm : ∀ y∈B, UnitBox y) (pos : 0<L)
    (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (budget : (b j).natAbs + weight (fun y : Vec I => y j) B * L ≤ 2*L)
    (safe : ¬(3:Int)∣(minor (c::B) (j::rs)).natAbs) :
    (minor (b::B) (j::rs)).natAbs ≤ 222*L := by
  have low := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left _ _) budget) pos
  have first : ∃ x∈B, x j=0 ∧ Inside rs x := by
    obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := two_small len nd low
    by_cases ax : Inside rs x
    · exact ⟨_,hx,ex,ax⟩
    exact ⟨_,hy,ey,Classical.byContradiction (fun ay =>
      no_pair sm safe hx hy ne ax ay (by rw [ex,ey]; decide))⟩
  obtain ⟨x,hx,zero,ix⟩ := first
  have run (y z t : Vec I) (order : B.Perm [x,y,z,t])
      (inside : Inside rs y ∧ (y j).natAbs≤1) :
      (minor (b::B) (j::rs)).natAbs ≤ 222*L := by
    have w := weight_mono (fun v : Vec I => v j) (order.nodup_iff.mp nd) order.symm.subset
    have cap := Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right L w) _) budget
    rw [abs_perm (List.Perm.cons _ order)]
    exact both_case l (sm _ hx) (sm _ (order.symm.subset (by simp)))
      (sm _ (order.symm.subset (by simp))) (sm _ (order.symm.subset (by simp)))
      ix inside.1 pos rhs zero inside.2 cap
  have lead : ∃ a, B.Perm (x::a) := by
    obtain ⟨u,v,e⟩ := List.mem_iff_append.mp hx
    exact ⟨u++v,e.symm ▸ List.perm_middle⟩
  obtain ⟨a,p⟩ := lead
  have lc := p.length_eq.symm.trans len
  obtain _|⟨y,a⟩ := a
  · simp at lc
  obtain _|⟨z,a⟩ := a
  · simp at lc
  obtain _|⟨t,a⟩ := a
  · simp at lc
  have nil : a=[] := by simpa using lc
  subst a
  have n := p.nodup_iff.mp nd
  have w := weight_mono (fun v : Vec I => v j) n p.symm.subset
  simp only [weight] at w
  have g : (y j).natAbs+(z j).natAbs+(t j).natAbs≤2 := by omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
  have pick := second (y:=y) (z:=z) (t:=t) sm safe (p.symm.subset (by simp))
    (p.symm.subset (by simp)) (p.symm.subset (by simp))
    n.2.1.1 n.2.1.2 n.2.2.1 g
  rcases pick with ay|az|at'
  · exact run y z t p ay
  · exact run z y t (p.trans (.cons _ (.swap _ _ _))) az
  exact run t y z (p.trans (.cons _ (List.perm_middle (l₁:=[y,z]) (l₂:=[])))) at'

theorem pivot_four (len : B.length=4) (l : rs.length=4) (nd : B.Nodup)
    (sm : ∀ y∈B, ∀ i, -1≤y i ∧ y i≤2) (pos : 0<L)
    (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (budget : (b j).natAbs + weight (fun y : Vec I => y j) B * L ≤ 2*L)
    (large : 222*L<N)
    (eq : (minor (b::B) (j::rs)).natAbs = N*(minor (c::B) (j::rs)).natAbs) :
    minor (c::B) (j::rs)=0 := by
  apply Classical.byContradiction
  intro n
  by_cases dvd : (3:Int)∣(minor (c::B) (j::rs)).natAbs
  · have d := sparse_bound (l.trans len.symm) sm pos rhs budget
    rw [len,show box 4=135 by decide] at d
    have k : 3 ≤ (minor (c::B) (j::rs)).natAbs := by
      have := Int.natAbs_ne_zero.mpr n
      omega
    have v := Nat.mul_le_mul_left N k
    omega
  have bound := exact_pivot len l nd sm pos rhs budget dvd
  have p := Nat.le_mul_of_pos_right N (Int.natAbs_pos.mpr n)
  omega

theorem sparse_solve (len : A.length ≤ 4) (small : ∀ x∈A, ∀ i, -1 ≤ x i ∧ x i ≤ 2)
    (pos : 0 < L) (rhs : ∀ i, -(L:Int) ≤ b i ∧ b i ≤ 2*(L:Int))
    (j : I) (hit : ∃ x∈A, x j ≠ 0)
    (budget : (b j).natAbs + weight (fun x : Vec I => x j) A * L ≤ 2*L)
    (large : 222*L < N) (sol : Span A (fun i => (N:Int)*c i-b i)) :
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



end Exact

end Breakpoint.Sharper
