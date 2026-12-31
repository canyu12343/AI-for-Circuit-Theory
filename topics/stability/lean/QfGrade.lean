import QfPeriod
import QfSupport

/- A grade is represented by any integer modulo q.
   Supports refer to exact coefficients, before evaluating the displacement. -/
namespace Breakpoint.Project
open RootThree
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

variable {q d i j t u : Int} {x y z : Poly} {a b : Mon} {G : Cells}

theorem coeff_witness (h : Poly.coeff x i ≠ 0) : i ∈ x.map Mon.s := by
  induction x with
  | nil => exact (h rfl).elim
  | cons a x ih =>
    by_cases e:a.s=i
    · exact List.mem_map.mpr ⟨_,List.mem_cons_self,e⟩
    have m : Poly.coeff x i ≠ 0 := by
      simpa [Poly.coeff,Poly.test,Mon.test,Poly.atExp,e,Rat.mul_zero,Rat.zero_add] using h
    exact List.mem_cons_of_mem _ (ih m)

def uniq : List Int → List Int
  | [] => []
  | a::l => if a∈l then uniq l else a::uniq l

@[simp] theorem mem_uniq (l : List Int) : i∈uniq l ↔ i∈l := by
  induction l with
  | nil => simp [uniq]
  | cons a l ih =>
    rw [uniq]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem nd_uniq (l : List Int) : (uniq l).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih => rw [uniq];split <;> simp_all

def Active (q : Int) (x : Poly) (i : Int) :=
  ∃ e, e%q=i%q ∧ Poly.coeff x e≠0

theorem act_congr (h : i%q=j%q) : Active q x i ↔ Active q x j := by
  unfold Active;rw [h]

theorem sub_congr (h : i%q=j%q) (t : Int) : (i-t)%q=(j-t)%q := by
  rw [Int.sub_emod,Int.sub_emod j,h]

theorem add_congr (h : i%q=j%q) (t : Int) : (i+t)%q=(j+t)%q := by
  rw [Int.add_emod,Int.add_emod j,h]

def support (q : Int) (x : Poly) :=
  uniq (((x.map Mon.s).filter (fun i => decide (Poly.coeff x i ≠ 0))).map (· % q))

def width (q : Int) (x : Poly) := (support q x).length

theorem nd (q : Int) (x : Poly) : (support q x).Nodup := nd_uniq _

theorem mem_support : i∈support q x ↔ i%q=i ∧ Active q x i := by
  simp only [support,mem_uniq,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨_,z⟩,rfl⟩
    exact ⟨Int.emod_emod _ _,j,(Int.emod_emod _ _).symm,z⟩
  rintro ⟨hi,j,e,c⟩
  exact ⟨j,⟨List.mem_map.mp (coeff_witness c),c⟩,e.trans hi⟩

theorem mem_res : i%q∈support q x ↔ Active q x i := by
  rw [mem_support,act_congr (Int.emod_emod _ _)]
  simp

theorem width_pos (q : Int) (h : nonzero x) : 0<width q x := by
  obtain ⟨i,p⟩:=h
  exact List.length_pos_of_mem (mem_res (i:=i) (q:=q) (x:=x) |>.mpr ⟨i,rfl,p⟩)

def shifted (q : Int) (x : Poly) (u : Int) := (support q x).map (fun i => (i+u)%q)

theorem len_shift (q : Int) (x : Poly) (u : Int) :
    (shifted q x u).length=width q x := List.length_map _

theorem mem_shift : i∈shifted q x u ↔ i%q=i ∧ Active q x (i-u) := by
  constructor
  · intro h
    obtain ⟨j,t,rfl⟩:=List.mem_map.mp h
    obtain ⟨_,v⟩:=mem_support.mp t
    refine ⟨Int.emod_emod _ _,?_⟩
    have e := sub_congr (Int.emod_emod (j+u) q) u
    rw [show j+u-u=j by omega] at e
    exact (act_congr e).mpr v
  rintro ⟨e,v⟩
  refine List.mem_map.mpr ⟨_,mem_res.mpr v,?_⟩
  have h := add_congr (Int.emod_emod (i-u) q) u
  rw [show i-u+u=i by omega,e] at h
  exact h

def part (q : Int) (x : Poly) (i : Int) := x.filter (fun m => decide (m.s%q=i%q))

theorem part_coeff (q i j : Int) (x : Poly) :
    Poly.coeff (part q x i) j = if j%q=i%q then Poly.coeff x j else 0 := by
  unfold part Poly.coeff
  induction x with
  | nil => simp [Poly.test]
  | cons a x ih =>
    rw [List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> simp only [Poly.test,ih,Mon.test,Poly.atExp] <;> grind

def weight (q d i : Int) : Seq :=
  fun n => if n%q=i%q then tw (d*((n-i)/q)) else 0

def comp (q d : Int) (x : Poly) (i : Int) := Poly.test x (weight q d i)

theorem comp_part (q d i : Int) (x : Poly) :
    comp q d x i = comp q d (part q x i) i := by
  unfold comp part
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> simp only [Poly.test,ih,Mon.test,weight] <;> grind

theorem comp_zero (h : ¬Active q x i) (d : Int) : comp q d x i=0 := by
  have e : Poly.Equal (part q x i) [] := by
    intro j
    rw [part_coeff]
    change _=0
    split
    · rename_i he
      exact Classical.byContradiction (fun a=>h ⟨_,he,a⟩)
    rfl
  rw [comp_part]
  exact e.testEq _

theorem comp_add (q d i : Int) (x y : Poly) :
    comp q d (x++y) i=comp q d x i+comp q d y i := by
  unfold comp
  induction x with
  | nil => simp [Poly.test,Rat.zero_add]
  | cons a x ih => simp only [List.cons_append,Poly.test,ih,Rat.add_assoc]

theorem comp_scale (q d i : Int) (x : Poly) (a : Mon) :
    comp q d (scaleP a x) i=a.r*comp q d x (i-a.s) := by
  have h : ∀ n, weight q d i (a.s+n)=weight q d (i-a.s) n := by
    intro n
    have e : (a.s+n)%q=i%q ↔ n%q=(i-a.s)%q := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show a.s+n-i=n-(i-a.s) by omega]
    simp only [weight,e,show a.s+n-i=n-(i-a.s) by omega]
  unfold comp scaleP
  induction x with
  | nil => simp [Poly.test,Rat.mul_zero]
  | cons m x ih =>
    simp only [List.map_cons,Poly.test,ih,Mon.test,Mon.mul_s,Mon.mul_r,h]
    grind only

theorem comp_eq (n : q≠0) (h : i%q=j%q) (d : Int) (x : Poly) :
    DyadicEq (comp q d x i) (comp q d x j) := by
  obtain ⟨t,ht⟩:=Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm)
  have e : ∀ k,weight q d i k=tw (d*t)*weight q d j k := by
    intro k
    have r : k-i=k-j+q*t := by omega
    simp only [weight,h,r,Int.add_mul_ediv_left _ _ n,Int.mul_add,tw_add]
    split <;> grind
  refine ⟨_,show SignedPower (tw (d*t)) from ⟨_,.inl rfl⟩,?_⟩
  unfold comp
  induction x with
  | nil => simp [Poly.test,Rat.mul_zero]
  | cons a x ih =>
    simp only [Poly.test,ih,Mon.test,e]
    grind only

structure Edge (x y z : Poly) (a b : Mon) : Prop where
  ca : SignedPower a.r
  cb : SignedPower b.r
  eq : Poly.Equal z (scaleP a x ++ scaleP b y)
  nz : nonzero z

namespace Edge

theorem coeff (e : Edge x y z a b) (i : Int) :
    Poly.coeff z i=a.r*Poly.coeff x (i-a.s)+b.r*Poly.coeff y (i-b.s) := by
  rw [e.eq i,pcoeff_append,pcoeff_scale,pcoeff_scale]

theorem component (e : Edge x y z a b) (q d i : Int) :
    comp q d z i=a.r*comp q d x (i-a.s)+b.r*comp q d y (i-b.s) := by
  have h : comp q d z i=comp q d (scaleP a x ++ scaleP b y) i:=e.eq.testEq _
  rw [h,comp_add,comp_scale,comp_scale]

theorem flip (e : Edge x y z a b) : Edge y x z b a := by
  refine ⟨e.cb,e.ca,?_,e.nz⟩
  intro j
  rw [e.eq j,pcoeff_append,pcoeff_append,Rat.add_comm]

theorem source (e : Edge x y z a b) (h : Active q z i) :
    Active q x (i-a.s) ∨ Active q y (i-b.s) := by
  obtain ⟨j,hj,k⟩:=h
  rw [e.coeff] at k
  by_cases p : Poly.coeff x (j-a.s)=0
  · refine .inr ⟨_,sub_congr hj b.s,?_⟩
    intro w;apply k;rw [p,w];grind only
  exact .inl ⟨_,sub_congr hj a.s,p⟩
end Edge


def paid (q : Int) (x y z : Poly) (a b : Mon) :=
  (support q z).filter (fun i => decide (Active q x (i-a.s) ∧ Active q y (i-b.s)))

theorem mem_paid : i∈paid q x y z a b ↔
    i∈support q z ∧ Active q x (i-a.s) ∧ Active q y (i-b.s) := by
  simp [paid]

theorem Edge.merge (e : Edge x y z a b) (q : Int) :
    QfSupport.Merge (shifted q x a.s) (shifted q y b.s) (support q z) (paid q x y z a b) := by
  refine ⟨nd _ _,List.filter_sublist.nodup (nd _ _),?_,?_⟩
  · intro i h
    have ⟨r,w⟩:=mem_support.mp h
    rcases e.source w with w|w
    · exact List.mem_append.mpr (.inl (mem_shift.mpr ⟨r,w⟩))
    exact List.mem_append.mpr (.inr (mem_shift.mpr ⟨r,w⟩))
  intro i h
  obtain ⟨p,r,t⟩:=mem_paid.mp h
  have f:=(mem_support.mp p).1
  exact ⟨p,mem_shift.mpr ⟨f,r⟩,mem_shift.mpr ⟨f,t⟩⟩

theorem Edge.price (e : Edge x y z a b) (q : Int) :
    let k := (paid q x y z a b).length
    width q z + k ≤ width q x + width q y ∧ k≤width q x ∧ k≤width q y := by
  have m:=e.merge q
  exact ⟨by simpa only [len_shift,width] using m.cost,by simpa only [len_shift] using m.costLeft,
    by simpa only [len_shift] using m.costRight⟩

/-- A homogeneous output has at most one active grade. -/
def Simple (q : Int) (x : Poly) := width q x ≤ 1

theorem Simple.eq (h : Simple q x) (p : Active q x i) (t : Active q x j) : i%q=j%q := by
  apply Classical.byContradiction
  intro neq
  have nd' : [i%q,j%q].Nodup := by simp [neq]
  have a : [i%q,j%q] ⊆ support q x := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|w
    · exact mem_res.mpr p
    exact (List.mem_singleton.mp w).symm ▸ mem_res.mpr t
  have b:=nd'.length_le_of_subset a
  change 2≤width q x at b
  unfold Simple at h;omega

theorem Simple.of_center (h : ∀ j, Poly.coeff x j≠0 → j%q=i%q) : Simple q x := by
  have s : support q x ⊆ [i%q] := by
    intro j e
    obtain ⟨r,m,g,b⟩:=mem_support.mp e
    exact List.mem_singleton.mpr ((g.trans r).symm.trans (h m b))
  exact (nd _ _).length_le_of_subset s

theorem Simple.center (h : Simple q x) (n : nonzero x) :
    ∃ i, ∀ j, j%q≠i%q → Poly.coeff x j=0 := by
  obtain ⟨i,a⟩:=n
  refine ⟨i,fun j t=>Classical.byContradiction (fun u=>t ?_)⟩
  exact h.eq ⟨j,rfl,u⟩ ⟨_,rfl,a⟩

theorem base_simple (q : Int) : Simple q [1] := by
  apply Simple.of_center (i:=0)
  intro j w
  have e:=coeff_witness w
  simp at e
  rw [e]

theorem base_one (q d : Int) : comp q d [1] 0=1 := by
  simp [comp,Poly.test,Mon.test,weight,Rat.add_zero]

theorem base_active (q : Int) : Active q [1] 0 :=
  ⟨0,rfl,by simp [Poly.coeff,Poly.test,Mon.test,Poly.atExp,Rat.add_zero]⟩

end
end Breakpoint.Project
