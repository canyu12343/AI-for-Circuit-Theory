import CyclicTightGate
import QfPeriod

/-!
The circuit lift with the smaller threshold. The downstream interface
agrees with Valid.program except for the improved constants.
-/
namespace Breakpoint.Tight
open RootThree Gap
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 950000

variable {l T : V} {N N' k M L : Nat}
  {u v : Vec Nat} {P : Int → PolyZ} {q : Int}

def mark (k M : Nat) := (M*(2^(k+1)+1)).log2
def onset (k M : Nat) := mark k M * box (k+1)
def period (k : Nat) := lc (box k)

theorem mark_pos (k : Nat) (m : 1≤M) : 0 < mark k M := by
  have l : 2 ≤ 2^(k+1)+1 := by have := Nat.two_pow_pos (k+1); omega
  have p : 2 ≤ M*(2^(k+1)+1) := Nat.le_trans l (Nat.le_mul_of_pos_left _ m)
  exact (Nat.le_log2 (by omega : M*(2^(k+1)+1)≠0)).mpr p

theorem mark_le (k M : Nat) : mark k M ≤ cutMark k M := by
  unfold mark
  by_cases zero : M*(2^(k+1)+1)=0
  · rw [zero]
    exact Nat.zero_le _
  have e : M*(2^(k+1)+1)<2^(cutMark k M+1) := by
    rw [Nat.pow_succ 2 (cutMark k M)]
    have := Nat.two_pow_pos (cutMark k M)
    have := cutMark_bound k M
    omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr e)

theorem onset_le (k M : Nat) : onset k M ≤ Breakpoint.onset k M := by
  unfold onset Breakpoint.onset
  refine Nat.le_trans (Nat.mul_le_mul (mark_le _ _) (box_size _)) ?_
  rw [size]
  exact Nat.le_of_eq (by grind only)

theorem four_constants (M : Nat) :
    box 4 = 135 ∧ onset 4 M = 648 * mark 4 M := by
  refine ⟨by decide,?_⟩
  rw [onset,show box 5 = 648 by decide,Nat.mul_comm]

def Ready (r : List Nat) (N M L : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat)
    (P : Int→PolyZ) (T l : V) (G : Cells) : Prop :=
  ∀ x∈1::l, ∃ w : Row, Paths r N L u w (Extra T l).length (M*2^(Extra T l).length) ∧
    val r N u w=(x:Rat) ∧ liftedRow r N u q v w∈G ∧ (x∈T → w=neutral (P x))

theorem Ready.base (r : List Nat) (u v : Vec Nat) (q : Int) (P : Int → PolyZ)
    (h : 1∉T) (m : 1≤M) (nn : L<N) : Ready r N M L u q v P T [] [[1]] := by
  intro x mem
  rw [List.mem_singleton] at mem
  subst x
  have hp : Height oneZ M := by simp [Height,oneZ]; exact m
  refine ⟨neutral oneZ,?_,by simp [oneZ,atN,evalPow,sigma,Rat.add_zero],?_,fun f => (h f).elim⟩
  · simpa [Extra] using neutral_paths r u 0 hp nn
  simp [oneZ,lifted,packet,show (1 : Mon) = Mon.mk 1 0 from rfl]

theorem Ready.extend {r : List Nat} {G : Cells} {w : Row} {x : Int} {z0 : Poly}
    (ready : Ready r N M L u q v P T l G) (he : 0<x)
    (b : Paths r N L u w (Extra T (x::l)).length (M*2^(Extra T (x::l)).length))
    (e : val r N u w=(x:Rat)) (exactLabel : x∈T → w=neutral (P x))
    (new : liftedRow r N u q v w=z0) :
    nonzero z0 ∧ Ready r N M L u q v P T (x::l) (z0::G) := by
  subst z0
  constructor
  · apply packet_live
    change val r N u w ≠ 0
    rw [e]
    intro eq
    have d : (x:Rat)=((0:Int):Rat) := eq
    have := Rat.intCast_inj.mp d
    omega
  intro i mi
  by_cases t : i=x
  · subst i
    exact ⟨_,b,e,List.mem_cons_self,exactLabel⟩
  have k : i∈1::l := by simp only [List.mem_cons] at mi ⊢; grind only
  obtain ⟨p,hp,f,m',a⟩ := ready _ k
  have l' : (Extra T l).length≤(Extra T (x::l)).length := by rw [count_earlier]; omega
  exact ⟨p,hp.mono l' (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) l')),f,
    List.mem_cons_of_mem _ m',a⟩

theorem budget_light {h : Nat} (lt : h≤k) (e : M*(2^(k+1)+1)<2^(L+1)) :
    M*2^h + M*2^h + M < 2^(L+1) := by
  have g : M*2^h ≤ M*2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt)
  rw [Nat.pow_succ, Nat.mul_add,← Nat.mul_assoc,Nat.mul_one] at e
  omega

/-- The window bound is retained through helper expansions and reset
    at each target. -/
theorem lift_plan (p : Plan T u l) (odd : ∀ x∈l, IsOdd x) (model : Table P T N M)
    (m : 1≤M) (nn : L<N) (rows : M*(2^(k+1)+1)<2^(L+1))
    (h : (Extra T l).length≤k) (rate : Rates (List.range k) N L u q v) :
    ∃ G : Cells, Formal G ∧ G.length=l.length+1 ∧ Ready (List.range k) N M L u q v P T l G := by
  induction p with
  | base => exact ⟨_,.base,rfl,.base _ _ _ _ _ model.1 m nn⟩
  | @push l a b x s _ ha hb g pos sel ih =>
    rw [count_earlier] at h
    have le : (Extra T l).length ≤ k := by omega
    have old : ∀ t∈l, IsOdd t := fun t ht => odd t (List.mem_cons_of_mem _ ht)
    have good : ∀ t∈1::l, IsOdd t := List.forall_mem_cons.mpr ⟨one_odd,old⟩
    obtain ⟨G,f,len,d⟩ := ih old le
    obtain ⟨a',pa,ea,ia,_⟩ := d _ ha
    obtain ⟨b',pb,eb,ib,_⟩ := d _ hb
    obtain ⟨c,d',eq⟩ := g
    rw [← ea,← eb] at eq
    by_cases t : x∈T
    · obtain ⟨height,atx⟩ := model.2 x t
      let w := neutral (P x)
      have z : val (List.range k) N u w=(x:Rat) := (neutral_val ..).trans atx
      have bound := neutral_paths (List.range k) u (Extra T l).length height nn
      obtain ⟨shift,H⟩ := rate.output List.nodup_range pa pb bound
        (budget_light le rows) c d' s ⟨a,good _ ha,ea⟩ ⟨b,good _ hb,eb⟩
        ⟨x,odd _ List.mem_cons_self,z⟩ (eq.trans z.symm)
      have nb : Paths (List.range k) N L u w (Extra T (x::l)).length
          (M*2^(Extra T (x::l)).length) := by
        rw [count_earlier,ite_eq_left t,Nat.add_zero]
        exact bound.mono (Nat.le_refl _) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      obtain ⟨nz,next⟩ := d.extend pos nb z (fun _ => rfl) rfl
      exact ⟨_,.step f ia ib (c.signed s) (d'.signed s) H nz,by simp [len],next⟩
    rw [ite_eq_right t] at h
    have mh : (Extra T l).length∈List.range k := List.mem_range.mpr h
    obtain ⟨w,pw,ew,g0⟩ := build_aux List.nodup_range mh pa pb c d' q v
    rw [sel t] at eq
    have z := ew.trans eq
    have nb : Paths (List.range k) N L u w (Extra T (x::l)).length
        (M*2^(Extra T (x::l)).length) := by
      rw [count_earlier,ite_eq_right t,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
      exact pw
    obtain ⟨nz,next⟩ := d.extend pos nb z (fun h => (t h).elim) rfl
    have e : Poly.Equal (liftedRow (List.range k) N u q v w)
        (scaleP (c.asMon (u (Extra T l).length) (v (Extra T l).length))
          (liftedRow (List.range k) N u q v a') ++
         scaleP (d'.asMon (u (Extra T l).length) (v (Extra T l).length))
          (liftedRow (List.range k) N u q v b')) := by intro i; rw [g0]
    exact ⟨_,.step f ia ib (c.signed _) (d'.signed _) e nz,by simp [len],next⟩

theorem lift_graph (c : Circuit l) (out : Outputs T l) (nd : T.Nodup)
    (model : Table P T N M) (m : 1≤M) (large : onset k M<N)
    (budget : l.length≤T.length+k) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box k ∧ ∃ G : Cells, Formal G ∧ G.length=l.length+1 ∧
      ∀ x∈T, lifted (P x) N q∈G := by
  have le := count_extra nd model.1 out
  have l0 : (Extra T l).length ≤ k := by omega
  obtain ⟨u,p⟩ := plan T c
  obtain ⟨q,n,bq,v,h⟩ := rates u List.nodup_range
    (by simp : (List.range k).length≤k) (mark_pos k m) large
  have enough : mark k M < N := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (show 0<box (k+1) from Nat.zero_lt_succ _)) large
  obtain ⟨G,f,len,d⟩ := lift_plan p (fun x hx => (c.good x hx).2)
    model m enough Nat.lt_log2_self l0 h
  refine ⟨q,n,bq,G,f,len,?_⟩
  intro x t
  obtain ⟨w,_,_,e,z⟩ := d _ (out _ t)
  rw [z t,neutral_lift] at e
  exact e

theorem lift_cost (c : FreeCut.Cost T (T.length+k)) (nd : T.Nodup)
    (model : Table P T N M) (m : 1≤M) (large : onset k M<N) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box k ∧ ∃ G : Cells, Formal G ∧ G.length≤T.length+k+1 ∧
      ∀ x∈T, lifted (P x) N q∈G := by
  obtain ⟨l,w,o,len⟩ := c
  obtain ⟨q,hq,bq,G,f,n,t⟩ := lift_graph w o nd model m large len
  exact ⟨q,hq,bq,G,f,by omega,t⟩

variable {W : List PolyZ} {a b : PolyZ → Int}

theorem program (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1≤M) (large : onset k M<N) (c : demand W a k) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box k ∧ ∃ G : Cells, Formal G ∧ G.length≤W.length+k+1 ∧
      ∀ p∈W, lifted p N q∈G := by
  obtain ⟨P,ht,hl⟩ := h.lookup bound
  obtain ⟨q,qn,bq,G,f,n,outs⟩ := lift_cost (k:=k) (by simpa only [List.length_map,demand] using c)
    h.distinct ht m large
  refine ⟨q,qn,bq,G,f,by simpa using n,?_⟩
  intro p hp
  specialize outs (a p) (List.mem_map.mpr ⟨_,hp,rfl⟩)
  rwa [hl p hp] at outs

theorem transfer_witness (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1≤M) (large : onset k M<N) (c : demand W a k) :
    ∃ u : Nat, 0<u ∧ u≤box k ∧ ∀ N' b, Valid W N' b →
      (u:Int) ∣ (N':Int)-(N:Int) → demand W b k := by
  obtain ⟨q,qn,bq,G,f,n,o⟩ := program h bound m large c
  exact ⟨q.natAbs,Int.natAbs_pos.mpr qn,bq,fun _ _ h' d =>
    f.transfer n o h' (Int.natAbs_dvd.mp d)⟩

theorem period_pos (k : Nat) : 0 < period k := lc_pos _

theorem budget_propagates (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W, Height p M) (m : 1≤M) (large : onset k M<N)
    (shift : (period k:Int) ∣ (N':Int)-(N:Int)) (c : demand W a k) : demand W b k := by
  obtain ⟨u,p,bq,go⟩ := transfer_witness h bound m large c
  exact go N' b h' (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (lc_cover p bq)) shift)

theorem periodicity (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W, Height p M) (m : 1≤M)
    (large : onset k M<N) (large' : onset k M<N')
    (shift : (period k:Int) ∣ (N':Int)-(N:Int)) : demand W a k ↔ demand W b k := by
  have rev : (period k:Int) ∣ (N:Int)-(N':Int) := by
    rw [← Int.neg_sub]
    exact Int.dvd_neg.mpr shift
  exact ⟨budget_propagates h h' bound m large shift,budget_propagates h' h bound m large' rev⟩

end Breakpoint.Tight
