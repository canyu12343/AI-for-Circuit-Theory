import FsDirect
import FsFinite

/- Corollary for the original seven-target theorem. The improved minor
   bound removes p=53 and allows shorter onset bounds for both parities. -/
namespace FiniteShift.Tiny
open RootThree Breakpoint
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 1000000

variable {p N e t : Nat} [NeZero p] {E : List (State p)} {A W : Cells} {q α : Int}

theorem chain_vectors (C : Chain A W) (env : ∀ f∈A, ∃ u∈E,Represents α f u) :
    ∃ l, Run E l ∧ l.length=W.length ∧ ∀ f∈A++W, ∃ u∈E++l,Represents α f u := by
  induction C with
  | start => exact ⟨[],.root,rfl,by simpa using env⟩
  | @push a b w m n prev ha hb hm hn ih =>
    obtain ⟨l,r,bound,h⟩:=ih
    obtain ⟨u,mu,eu⟩:=h _ ha
    obtain ⟨v,mv,ev⟩:=h _ hb
    obtain ⟨s,t,i,j,y⟩:=eu.step ev hm hn (h:=scaleP m a++scaleP n b) (fun _=>rfl)
    refine ⟨_,.step r mu mv s t i j,by simp [bound],?_⟩
    intro x hx
    by_cases z:x=scaleP m a ++ scaleP n b
    · subst x
      exact ⟨_,List.mem_append_right _ List.mem_cons_self,y⟩
    have o:x∈A++w :=
      List.mem_append.mpr ((List.mem_append.mp hx).imp_right fun a=>(List.mem_cons.mp a).resolve_left z)
    obtain ⟨y,my,e⟩:=h _ o
    exact ⟨_,List.mem_append.mpr ((List.mem_append.mp my).imp_right (List.mem_cons_of_mem _)),e⟩

theorem chain43 {Z : List PolyZ} {goal : PolyZ} (safe : q%43≠0)
    (C : Chain (Printed N q (oneZ::Z)) W) (len : W.length≤t)
    (out : ∃ w∈Printed N q (oneZ::Z)++W,Poly.Equal (lifted goal N q) w) :
    Witness (origin 43::Z.map (image 43 (N%2))) (image 43 (N%2) goal) t := by
  obtain ⟨a,inv⟩:=inverse_of_table (p:=43) _ safe (by decide)
  let E:=origin 43::Z.map (image 43 (N%2))
  have env : ∀ f∈Printed N q (oneZ::Z), ∃ u∈E,Represents a f u := by
    intro f m
    obtain ⟨x,v,rfl⟩:=List.mem_map.mp m
    rcases List.mem_cons.mp v with rfl|v
    · have e : image 43 (N%2) oneZ=origin 43 := by
        funext i
        simp [image,scalar,oneZ,origin,parity]
      exact ⟨_,e.symm ▸ (show origin 43∈E from List.mem_cons_self),image_lifted _ _ inv⟩
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,v,rfl⟩),image_lifted _ _ inv⟩
  obtain ⟨l,r,w,h⟩:=chain_vectors C env
  obtain ⟨x,m,b⟩:=out
  obtain ⟨u,mu,e⟩:=h _ m
  have g : Represents a x (image 43 (N%2) goal) := by
    intro i
    rw [←b.testEq]
    exact image_lifted _ _ inv _
  refine ⟨_,by omega,r,u,mu,?_⟩
  rw [e.unique g]
  exact Matches.refl _

end FiniteShift.Tiny

namespace FiniteShift.Seven
open RootThree Breakpoint Tiny ParitySeven
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 1000000
variable {N t L : Nat} {l : V}

theorem compact_lower (empty : ¬Search 43 (N%2) t) (s : t≤5)
    (large : Room t L N) (mass : 2*2^t+2≤2^L)
    (r : FreeCut.Run (bank (2^N)) l) (out : T (2^N)∈l) : t<l.length := by
  apply Classical.byContradiction
  intro h
  have rp : Height (row target) 2 ∧ atN (row target) N=(T (2^N):Rat) ∧
      Rows N 2 (bank (2^N)) bankRows := by
    have a:=rows N
    unfold targets at a
    cases a with
    | cons d e b => exact ⟨d,e,b⟩
  obtain ⟨d,e,b⟩:=rp
  obtain ⟨q,_,_,safe,W,C,len,a⟩:=lift_cut r out (supplied b (by decide)) d e (by omega)
    s large mass
  exact empty (visit_iff.mpr (chain43 safe C len a))

def compactCutoff (N : Nat) := if N%2=0 then 335 else 1512

theorem no_shorter_43 (even : ¬Search 43 0 4) (odd : ¬Search 43 1 5)
    (h : compactCutoff N<N) : NoShorter N := by
  dsimp only [NoShorter]
  intro l r m
  unfold compactCutoff at h
  unfold Limit
  split
  next e =>
    rw [ite_eq_left e] at h
    have b : ¬Search 43 (N%2) 4 := by rw [e];exact even
    exact compact_lower (L:=6) b (by decide) (room h (by decide)) (by decide) r m
  next e =>
    rw [ite_eq_right e] at h
    have b : ¬Search 43 (N%2) 5 := by rw [show N%2=1 by omega];exact odd
    exact compact_lower (L:=7) b (by decide) (room h (by decide)) (by decide) r m

theorem compact_exact (even : ¬Search 43 0 4) (odd : ¬Search 43 1 5)
    (h : compactCutoff N<N) (budget : Nat) :
    FreeCut.Cost (targets (2^N)) budget ↔ (if N%2=0 then 11 else 12)≤budget :=
  exactCost (by unfold compactCutoff at h;split at h <;> omega) (no_shorter_43 even odd h) budget

theorem seven_43 (even : ¬Search 43 0 4) (odd : ¬Search 43 1 5)
    (h : 1512<N) (budget : Nat) :
    FreeCut.Cost (targets (2^N)) budget ↔ (if N%2=0 then 11 else 12)≤budget :=
  compact_exact even odd (by unfold compactCutoff;split <;> omega) budget

#print axioms no_shorter_43
#print axioms seven_43
end FiniteShift.Seven
