import FgBudget

namespace Fixed.Low
open Ratios
open Probes (Tree Block)
theorem fill {n : Nat} {f : Fin n → Fin n}
    (inj : Function.Injective f) : Function.Surjective f := by
  intro y
  have nd : ((List.finRange n).map f).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (inj eq)) (List.nodup_finRange n))
  by_cases m : y ∈ (List.finRange n).map f
  · obtain ⟨x,_,e⟩ := List.mem_map.mp m
    exact ⟨x,e⟩
  have nd' := List.nodup_cons.mpr ⟨m,nd⟩
  have bad := nd'.length_le_of_subset (l₂ := List.finRange n) (fun a _ => List.mem_finRange a)
  simp at bad
  omega


theorem cover {n : Nat} (f g : Fin n → Int) (inj : Function.Injective f)
    (h : ∀ i, ∃ j, f i=g j) :
    ∃ p : Fin n → Fin n, Function.Injective p ∧ ∀ j, f (p j)=g j := by
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice h
  have one : Function.Injective s := by
    intro i j e
    apply inj
    rw [hs,hs j,e]
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice (fill one)
  refine ⟨r,fun {i j} e => ?_,fun i => ?_⟩
  · rw [←hr i,←hr j,e]
  · rw [hs,hr]

variable {m n : Nat} {t : Tree} {N : Net} {j : Axis} {i : Nat}

theorem Net.Run.matchCal (h : N.Run Gate m) (ok : N.Has m) :
    ∃ p : Axis → Axis, Function.Injective p ∧ ∀ j, calTarget (p j)=(N.pad j).out := by
  apply cover calTarget (fun j => (N.pad j).out) (fun _ _ => cal_inj)
  intro k
  rcases h.padOnly (ok.1 k) with e|⟨u,le,b⟩
  · exact e
  have v := b.enough (board_far k) (Dyadic.same _)
  rw [board_size] at v
  omega

theorem Full.excludes (h : Full Gate n t) (p : Part (board j) t.value (2^n)) :
    ¬t.uses (ask i) := by
  induction n generalizing t with
  | zero =>
    cases t with
    | one => exact fun g => p.excludes _ (Eq.symm g)
    | fork => contradiction
  | succ n ih =>
    cases t with
    | one => contradiction
    | fork z l r =>
      obtain ⟨a,b,c⟩ := h
      have p' : Part (board j) z (2^n+2^n) := by rw [←Nat.mul_two,←Nat.pow_succ];exact p
      obtain ⟨u,v,_⟩ := p'.cut c (Full.size a).1 (Full.size b).1
      intro q
      rcases q with e|e|e
      · exact p'.excludes _ e.symm
      · exact ih a u e
      · exact ih b v e

structure Trace (k : Axis) (x y z d : Int) where
  F : Part (board k) z 4
  L : Part (board k) x 2
  R : Part (board k) y 2
  D : Part (board k) d 2
  perm : (L.bits++R.bits).Perm F.bits
  disj : ∀ i ∈ F.bits, i ∉ D.bits

theorem Pad.parts {p : Pad} {x y z d : Int}
    (run : p.Ready Gate z d) (g : Gate x y z) (hx : Few x 2) (hy : Few y 2) (hd : Few d 2)
    (ok : calTarget j=p.out) :
    Nonempty (Trace j x y z d) ∧ ∀ i, ¬p.Hits (ask i) := by
  have P : Part (board j) p.out (8+8) := .whole (board_far _) ok (board_size _)
  have a := (Full.size run.tail).1
  have b := (Full.size run.oct).1
  have f := Few.join g hx hy
  have w := Few.join run.mid hd a
  obtain ⟨A,B,_⟩ := P.cut run.out (Few.join run.left f w) b
  obtain ⟨U,V,p1⟩ := A.cut run.left f w
  obtain ⟨C,D,p2⟩ := V.cut run.mid hd a
  obtain ⟨L,R,p3⟩ := U.cut g hx hy
  refine ⟨⟨⟨U,L,R,C,p3,fun i mi di => A.off p1 i mi ((Part.inherit p2).1 di)⟩⟩,?_⟩
  intro i seen
  rcases seen with e|e|e|e|e
  · exact Full.excludes run.tail D e
  · exact Full.excludes run.oct B e
  · exact V.excludes _ e.symm
  · exact A.excludes _ e.symm
  · exact P.excludes _ e.symm

end Fixed.Low
