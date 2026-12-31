import CyclicSharperTwoMark

/-!
A second interior entry cuts the four-by-four bound to 105.
Only the first three columns must be integral with unit scale.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

namespace TwoMark
variable {I : Type} {rs : List I} {x y z w : Vec I} {i j : I} {L : Nat}

private theorem checked {a b c d : List Int} {p : Four → Bool} {x : Four}
    (h : test a b c d p=true) (u : x.a∈a ∧ x.b∈b ∧ x.c∈c ∧ x.d∈d) :
    p x=true := by
  unfold test at h
  simp only [List.all_eq_true] at h
  exact h _ u.1 _ u.2.1 _ u.2.2.1 _ u.2.2.2

private theorem vertex {x y z : Four}
    (hx : x.a∈middle ∧ x.b∈ends ∧ x.c∈ends ∧ x.d∈ends)
    (hy : (y.a∈middle ∧ y.b∈ends ∧ y.c∈ends ∧ y.d∈ends) ∨
      (y.a∈ends ∧ y.b∈middle ∧ y.c∈ends ∧ y.d∈ends))
    (hz : z.a∈ends ∧ z.b∈ends ∧ z.c∈ends ∧ z.d∈ends) : cap x y z=true := by
  obtain ⟨h,g⟩ := table x hx
  rcases hy with a|b
  · exact checked (checked h a) hz
  · exact checked (checked g b) hz

def quad (a b c d : I) (x : Vec I) : Four := ⟨x a,x b,x c,x d⟩

private theorem exact_det (a b c d : I) (w x y z : Vec I) :
    let t := cof (quad a b c d x) (quad a b c d y) (quad a b c d z)
    minor [w,x,y,z] [a,b,c,d] = w a*t.a+w b*t.b+w c*t.c+w d*t.d := by
  have three (e f g : I) : minor [x,y,z] [e,f,g] =
      (x e*y f-x f*y e)*z g-(x e*y g-x g*y e)*z f+(x f*y g-x g*y f)*z e := by
    simp [minor,ext]
    grind (splits:=0) only
  change ext w (minor [x,y,z]) [a,b,c,d] = _
  simp only [quad,cof,ext,three,Int.sub_zero,Int.mul_neg]
  omega

private theorem times (x : Int) {w : Int} (h : -(L:Int)≤w ∧ w≤2*(L:Int)) :
    w*x ≤ score x * L := by
  unfold score
  split
  · next l =>
    have e := Int.mul_le_mul_of_nonneg_right h.1 (show 0≤ -x by omega)
    grind only
  · next l =>
    have e := Int.mul_le_mul_of_nonneg_right h.2 (show 0≤x by omega)
    grind only

private theorem absolute (t : Four) (a b c d : I)
    (h : ∀ i, -(L:Int)≤w i ∧ w i≤2*(L:Int))
    (ok : score t.a + score t.b + score t.c + score t.d ≤ 105 ∧
          score (-t.a) + score (-t.b) + score (-t.c) + score (-t.d) ≤ 105) :
    (w a*t.a+w b*t.b+w c*t.c+w d*t.d).natAbs ≤ 105*L := by
  have high (x y z r : Int) (l : score x+score y+score z+score r ≤ 105) :
      w a*x + w b*y + w c*z + w d*r ≤ 105*(L:Int) := by
    have := times x (h a)
    have := times y (h b)
    have := times z (h c)
    have := times r (h d)
    have p := Int.mul_le_mul_of_nonneg_right l (show 0≤(L:Int) by omega)
    rw [Int.add_mul,Int.add_mul,Int.add_mul] at p
    omega
  have hi := high _ _ _ _ ok.1
  have lo := high _ _ _ _ ok.2
  simp only [Int.mul_neg] at lo
  omega

def Marked (k : Option I) (x : Vec I) :=
  ∀ i, (some i=k → x i∈middle) ∧ (some i≠k → x i∈ends)

private theorem check_rows (a b c d : I) (nd : [a,b,c,d].Nodup) (which : j=a ∨ j=b)
    (h : ∀ i, -(L:Int)≤w i ∧ w i≤2*(L:Int))
    (hx : Marked (some a) x) (hy : Marked (some j) y) (hz : Marked none z) :
    (minor [w,x,y,z] [a,b,c,d]).natAbs ≤ 105*L := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have good : cap (quad a b c d x) (quad a b c d y) (quad a b c d z)=true := by
    apply vertex
    · exact ⟨(hx _).1 rfl,(hx _).2 (by grind only),(hx _).2 (by grind only),(hx _).2 (by grind only)⟩
    · rcases which with rfl|rfl
      · exact .inl ⟨(hy _).1 rfl,(hy _).2 (by grind only),(hy _).2 (by grind only),
          (hy _).2 (by grind only)⟩
      · exact .inr ⟨(hy _).2 (by grind only),(hy _).1 rfl,(hy _).2 (by grind only),
          (hy _).2 (by grind only)⟩
    · exact ⟨(hz _).2 (by simp),(hz _).2 (by simp),(hz _).2 (by simp),(hz _).2 (by simp)⟩
  rw [exact_det]
  unfold cap at good
  exact absolute _ _ _ _ _ h (of_decide_eq_true good)


private theorem average (k : Option I) (u : ∀ i, -1≤x i ∧ x i≤2)
    (mid : ∀ i, some i=k → 0≤x i ∧ x i≤1)
    (A B : List (Vec I)) (M : Nat)
    (all : ∀ t, Marked k t → (minor (A++t::B) rs).natAbs ≤ M) :
    (minor (A++x::B) rs).natAbs ≤ M := by
  classical
  let f : Int → Vec I := fun n i => if some i=k then x i else if n≤x i then 2 else -1
  have good : ∀ n, Marked k (f n) := by
    intro n i
    constructor
    · intro e
      have p := mid i e
      simp [f,e,middle]
      omega
    · intro e
      simp only [f,ite_eq_right e]
      split <;> simp [ends]
  have eq : (fun i => f 0 i + (f 1 i + f 2 i))=(fun i => 3*x i+0*x i) := by
    funext i
    have := u i
    unfold f
    by_cases e : some i=k
    · simp only [ite_eq_left e]
      omega
    simp only [ite_eq_right e]
    split <;> split <;> split <;> omega
  have p := minor_add A B (f 0) (fun i => f 1 i+f 2 i) rs
  rw [eq,minor_mix,minor_add] at p
  have := all (f 0) (good _)
  have := all (f 1) (good _)
  have := all (f 2) (good _)
  omega

private theorem arrange (l : rs.length=4) (a : i∈rs) (b : j∈rs) :
    ∃ d e f, rs.Perm [i,d,e,f] ∧ (j=i ∨ j=d) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp a
  have p : (s++i::t).Perm (i::(s++t)) := List.perm_middle
  have len : (s++t).length=3 := by
    have h := p.length_eq
    rw [List.length_cons] at h
    omega
  have w : ∃ d u, (s++t).Perm (d::u) ∧ (j=i ∨ j=d) := by
    rcases List.mem_cons.mp (p.subset b) with e|m
    · generalize s++t=r at len ⊢
      cases r with
      | nil => simp at len
      | cons d u => exact ⟨_,_,.refl _,.inl e⟩
    obtain ⟨g,h,eq⟩ := List.mem_iff_append.mp m
    exact ⟨j,g++h,eq.symm ▸ List.perm_middle,.inr rfl⟩
  obtain ⟨d,u,v,o⟩ := w
  have n : u.length=2 := by
    have := v.length_eq
    rw [List.length_cons] at this
    omega
  obtain _|⟨e,u⟩ := u
  · simp at n
  obtain _|⟨f,u⟩ := u
  · simp at n
  have nil : u=[] := by simpa using n
  subst u
  exact ⟨d,e,f,p.trans (.cons _ v),o⟩

theorem two_interior (l : rs.length=4)
    (h : ∀ i, -(L:Int)≤w i ∧ w i≤2*(L:Int))
    (sx : ∀ i, -1≤x i ∧ x i≤2) (sy : ∀ i, -1≤y i ∧ y i≤2)
    (sz : ∀ i, -1≤z i ∧ z i≤2)
    (hx : ∃ i∈rs, 0≤x i ∧ x i≤1) (hy : ∃ i∈rs, 0≤y i ∧ y i≤1) :
    (minor [w,x,y,z] rs).natAbs ≤ 105*L := by
  obtain ⟨a,ha,ax⟩ := hx
  obtain ⟨b,hb,by'⟩ := hy
  obtain ⟨d,e,f,p,which⟩ := arrange l ha hb
  by_cases nil : minor [w,x,y,z] rs=0
  · simp [nil]
  have nd := p.nodup_iff.mp (row_nd nil)
  rw [row_perm p]
  apply average (some a) sx (fun i eq => by cases eq; exact ax) [w] [y,z]
  intro x mx
  apply average (some b) sy (fun i eq => by cases eq; exact by') [w,x] [z]
  intro y my
  apply average none sz (fun i eq => by cases eq) [w,x,y] []
  intro z mz
  exact check_rows _ _ _ _ nd which h mx my mz

end TwoMark

end Breakpoint.Sharper
