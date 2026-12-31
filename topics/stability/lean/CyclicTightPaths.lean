import CyclicTightWindow
import QfExpand

/-! One charge per path on a short interval of consecutive exponents. -/
namespace Breakpoint.Tight
open RootThree
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

variable {r : List Nat} {u v : Vec Nat} {q : Int} {L N M h B C : Nat}
variable {a b w : Row} {j : Option Nat}

structure Paths (r : List Nat) (N L : Nat) (u : Vec Nat)
    (w : Row) (h B : Nat) : Prop where
  raw : BoundRow r N u w h B
  localCap : ∀ z, window L w Slot.a (index r N 0 u) z ≤ B

theorem spaced {x y z : Int} (large : L<N)
    (ax : z ≤ (N:Int)*x ∧ (N:Int)*x ≤ z + (L:Int))
    (ay : z ≤ (N:Int)*y ∧ (N:Int)*y ≤ z + (L:Int)) : x=y := by
  apply Classical.byContradiction
  intro ne
  have lo := Nat.le_mul_of_pos_right N (Int.natAbs_pos.mpr
    (show x-y≠0 by omega))
  have e : ((N:Int)*x-(N:Int)*y).natAbs ≤ L := by omega
  rw [← Int.mul_sub,Int.natAbs_mul,Int.natAbs_natCast] at e
  omega

theorem poly_window {p : PolyZ} (hp : Height p M) (large : L<N) (z : Int) :
    window L p Prod.fst (fun x => (N:Int)*x.2) z ≤ M := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := hp
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp a
    rw [window_cons]
    split
    next e =>
      have zero : window L xs Prod.fst (fun y => (N:Int)*y.2) z = 0 := by
        have eq : ∀ y∈xs, ¬(z ≤ (N:Int)*y.2 ∧ (N:Int)*y.2 ≤ z+(L:Int)) := by
          intro y hy h
          exact absent (List.mem_map.mpr ⟨_,hy,spaced large h e⟩)
        have zero_map (v : List (Int × Int)) : (v.map (fun _ => (0:Nat))).sum = 0 := by
          induction v with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        unfold window
        exact Eq.trans (congrArg List.sum (List.map_congr_left
          (fun y hy => ite_eq_right (eq y hy)))) (zero_map xs)
      rw [zero,Nat.add_zero]
      exact b x List.mem_cons_self
    rw [Nat.zero_add]
    exact ih ⟨nd,fun y hy => b y (List.mem_cons_of_mem _ hy)⟩

theorem neutral_paths {p : PolyZ} (r : List Nat) (u : Vec Nat) (h : Nat)
    (hp : Height p M) (large : L<N) : Paths r N L u (neutral p) h M := by
  refine ⟨neutral_bound r u h hp (by omega),?_⟩
  intro z
  simpa [window,neutral,Function.comp_def] using poly_window hp large z

theorem Paths.mono {h' B' : Nat}
    (a : Paths r N L u w h B) (hh : h≤h') (bb : B≤B') :
    Paths r N L u w h' B' :=
  ⟨a.raw.mono hh bb,fun z => Nat.le_trans (a.localCap z) bb⟩

theorem Paths.charge (p : Paths r N L u w h B) (m : Mult)
    (hj : ShiftAt r j) (nd : r.Nodup) (s z : Int) :
    window L (bumpRow w m j) Slot.a (index r N s u) z ≤ B := by
  refine Nat.le_trans (Nat.le_of_eq ?_) (p.localCap (z-m.b*pick j s u))
  simp only [bumpRow,window,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,bump_idx hj nd,p.raw.base s _ _ hx]
  have eq : (z ≤ m.b*pick j s u+index r N 0 u x ∧
      m.b*pick j s u+index r N 0 u x ≤ z+(L:Int)) ↔
      (z-m.b*pick j s u ≤ index r N 0 u x ∧
      index r N 0 u x ≤ z-m.b*pick j s u+(L:Int)) := by omega
  rcases m.unit with hz|hz <;> simp [eq,bump,hz]

theorem build_aux (nd : r.Nodup) (g : h∈r)
    (ha : Paths r N L u a h B) (hb : Paths r N L u b h B)
    (x y : Mult) (q : Int) (v : Vec Nat) :
    ∃ d, Paths r N L u d (h+1) (B+B) ∧
      val r N u d=x.rat (u h)*val r N u a + y.rat (u h)*val r N u b ∧
      liftedRow r N u q v d =
         scaleP (x.asMon (u h) (v h)) (liftedRow r N u q v a) ++
         scaleP (y.asMon (u h) (v h)) (liftedRow r N u q v b) := by
  have p : ShiftAt r (some h) := by intro i e; cases e; exact g
  refine ⟨_,⟨(ha.raw.shift_aux x g nd).append (hb.raw.shift_aux y g nd),?_⟩,?_,?_⟩
  · intro z
    rw [window_append]
    exact Nat.add_le_add (ha.charge _ p nd 0 _) (hb.charge _ p nd 0 _)
  · unfold val
    rw [evalPow_append,ha.raw.shift_eval _ p nd,hb.raw.shift_eval _ p nd]
    rfl
  unfold liftedRow
  rw [packet_append,ha.raw.shift_poly _ p nd,hb.raw.shift_poly _ p nd]
  rfl

end Breakpoint.Tight
