import CyclicSharperSign

/-!
A four-by-four box with an interior integer entry in one unit
column is bounded by 117 times the product of the column scales.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {I : Type} {rs : List I} {j : I} {x : Vec I} {A : List (Col I)}

private theorem sign_cols (C : List (Col I)) (pref : List (Vec I)) (cap : Nat)
    (h : cubeCols C)
    (mx : ∀ A, Signs A → A.length=C.length → (minor (pref++A) rs).natAbs ≤ cap) :
    (minor (pref++C.map Prod.fst) rs).natAbs ≤ cap * product C := by
  induction C generalizing pref with
  | nil => simpa [product] using mx [] (by simp [Signs]) rfl
  | cons x C ih =>
    have sm := (h x List.mem_cons_self).2
    have tail : cubeCols C := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have cap' : ∀ t, Sign t →
        (minor (pref ++ t::C.map Prod.fst) rs).natAbs ≤ cap * product C := by
      intro t st
      have more : ∀ A, Signs A → A.length=C.length →
          (minor ((pref++[t])++A) rs).natAbs ≤ cap := by
        intro A gs len
        simp only [List.append_assoc,List.singleton_append]
        apply mx (t::A) _ (by simp [len])
        intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact st
        exact gs _ m
      simpa using ih _ tail more
    have e := sign_col pref _ rs _ cap' sm
    rw [List.map_cons]
    exact Nat.le_trans e (Nat.le_of_eq (by simp only [product,List.map_cons,List.prod_cons]; grind only))


private theorem wcap (below : ∀ i, (x i).natAbs ≤ 3) (rs : List I) :
    weight x rs ≤ 3*rs.length := by
  induction rs with
  | nil => simp [weight]
  | cons i rs ih =>
    rw [weight,List.length_cons]
    have := below i
    omega

private theorem centre_cap (below : ∀ i, (x i).natAbs ≤ 3) (hit : (x j).natAbs≤1)
    (m : j∈rs) (l : rs.length=4) {B : List (Vec I)} (s : Signs B) (len : B.length=3) :
    (minor (x::B) rs).natAbs ≤ 40 := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp m
  have w : weight x (u++j::v) ≤ 10 := by
    have a := wcap below u
    have b := wcap below v
    rw [weight_append,weight]
    rw [List.length_append,List.length_cons] at l
    omega
  have t := ext_sub (m:=minor B) (rs:=u++j::v) (v:=4) x (by
    intro r _ hr
    have g := signs_small s (rs:=r) (by omega)
    rw [len,show cube 3=4 by decide] at g
    exact g)
  exact Nat.le_trans t (Nat.mul_le_mul_right 4 w)

private theorem left_cap (below : ∀ i, -1≤x i ∧ x i≤2) (hit : 0≤x j ∧ x j≤1)
    (m : j∈rs) (l : rs.length=4) (h : boxCols A) (len : A.length=3) :
    (minor (((x,1)::A).map (move (-1))) rs).natAbs ≤ 1080 * product A := by
  let B := A.map (fun x => (move (-1) x,3*x.2))
  have good : cubeCols B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,b⟩ := h y hy
    refine ⟨by dsimp; omega, ?_⟩
    intro i
    have := b i
    dsimp [move]
    omega
  have bound : ∀ i, (move (-1) (x,1) i).natAbs≤3 := by
    intro i
    have := below i
    dsimp [move]
    omega
  have strict : (move (-1) (x,1) j).natAbs≤1 := by dsimp [move]; omega
  have width : B.length=3 := by simp [B,len]
  have e := sign_cols B [move (-1) (x,1)] 40 (rs:=rs) good
    (fun _ s k => centre_cap bound strict m l s (k.trans width))
  rw [show product B = _ from scaled (move (-1)) A,len,← Nat.mul_assoc] at e
  simpa only [List.map_cons,B,List.singleton_append,List.map_map,Function.comp_def] using e

private theorem right_cap (below : ∀ i, -1≤x i ∧ x i≤2) (hit : 0≤x j ∧ x j≤1)
    (m : j∈rs) (l : rs.length=4) (h : boxCols A) (len : A.length=3) :
    (minor (((x,1)::A).map (move 2)) rs).natAbs ≤ 3456 * product A := by
  let B := (ones,1) :: A.map (fun x => (extra x,3*x.2))
  have good : cubeCols B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · simp [ones]
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp tail
    obtain ⟨a,b⟩ := h y hy
    refine ⟨by dsimp; omega, ?_⟩
    intro i
    cases i with
    | none => dsimp [extra]; omega
    | some i =>
      have := b i
      dsimp [extra,move]
      omega
  have bound : ∀ i, (extra (x,1) i).natAbs≤3 := by
    intro i
    cases i with
    | none => simp [extra]
    | some i =>
      have := below i
      dsimp [extra,move]
      omega
  have strict : (extra (x,1) (some j)).natAbs≤1 := by dsimp [extra,move]; omega
  have width : B.length=4 := by simp [B,len]
  let r := none::rs.map some
  have jmem : some j∈r := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨u,v,p⟩ := List.mem_iff_append.mp jmem
  have perm : r.Perm (some j::(u++v)) := p.symm ▸ List.perm_middle
  have lr : (u++v).length=4 := by
    have := perm.length_eq
    simp [r,l] at this
    simpa using this
  have e := sign_cols B [extra (x,1)] 128 (rs:=r) good (by
    intro C s k
    rw [row_perm perm]
    exact sign_corner s (k.trans width) lr bound strict)
  have prod : product B = 3^A.length * product A := by
    unfold B
    rw [← scaled extra A]
    simp only [product,List.map_cons,List.prod_cons,Nat.one_mul]
  rw [prod,len,← Nat.mul_assoc] at e
  rw [← border,List.map_cons,abs_perm (List.Perm.swap _ _ _)]
  simpa only [List.map_cons,B,List.singleton_append,List.map_map,Function.comp_def,r] using e

theorem interior_minor (below : ∀ i, -1≤x i ∧ x i≤2) (hit : 0≤x j ∧ x j≤1)
    (m : j∈rs) (l : rs.length=4) (h : boxCols A) (len : A.length=3) :
    (minor (x::A.map Prod.fst) rs).natAbs ≤ 117 * product A := by
  have a := left_cap below hit m l h len
  have b := right_cap below hit m l h len
  let C := (x,1)::A
  have e : C.length=4 := by simp [C,len]
  have u := Int.natAbs_add_le (2*minor (C.map (move (-1))) rs) (minor (C.map (move 2)) rs)
  rw [← interpolate,centre,e,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_pow,show (3:Int).natAbs = 3 from rfl,show (2:Int).natAbs = 2 from rfl] at u
  unfold C at u
  rw [List.map_cons] at u
  dsimp only at u
  omega

end Breakpoint.Sharper
