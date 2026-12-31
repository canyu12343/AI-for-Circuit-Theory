import CyclicSharperGate

/-!
A uniform threshold using at most one exceptional entry per row or
one explicit sparse pivot. The denominator bound is unchanged.
-/
namespace Breakpoint.Sharper
open Tight
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
open RootThree Gap

variable {l T : V} {N N' k M L : Nat}
  {u v : Vec Nat} {P : Int → PolyZ} {q : Int}

def factor (k : Nat) := max (2*box k) (spike (k+1))
def onset (k M : Nat) := mark k M * factor k
def period (k : Nat) := Tight.period k

theorem factor_pos (k : Nat) : 0<factor k := by
  have b : 0<box k := Nat.zero_lt_succ _
  unfold factor
  omega

theorem four_constants (M : Nat) :
    box 4 = 135 ∧ onset 4 M = 270 * mark 4 M := by
  refine ⟨by decide,?_⟩
  rw [onset,show factor 4 = 270 by decide,Nat.mul_comm]

/-- The window bound is retained through helper expansions and reset
    at each target. -/
theorem restricted_lift_plan (p : Plan T u l) (odd : ∀ x∈l, IsOdd x) (model : Table P T N M)
    (m : 1≤M) (nn : L<N) (rows : M*(2^(k+1)+1)<2^(L+1))
    (posL : 0<L) (clean : ¬Sparse (List.range k) N L u)
    (h : (Extra T l).length≤k) (rate : Restricted (List.range k) N L u q v) :
    ∃ G : Cells, Formal G ∧ G.length=l.length+1 ∧ Tight.Ready (List.range k) N M L u q v P T l G := by
  induction p with
  | base => exact ⟨_,.base,rfl,.base _ _ _ _ _ model.1 m nn⟩
  | @push l a b x s prev ha hb g pos sel ih =>
    rw [count_earlier] at h
    have le : (Extra T l).length ≤ k := by omega
    have old : ∀ t∈l, IsOdd t := fun t ht => odd t (List.mem_cons_of_mem _ ht)
    have good : ∀ t∈1::l, IsOdd t := List.forall_mem_cons.mpr ⟨one_odd,old⟩
    obtain ⟨G,f,len,d⟩ := ih old le
    obtain ⟨a',pa,ea,ia,_⟩ := d _ ha
    obtain ⟨b',pb,eb,ib,_⟩ := d _ hb
    have gate := g
    obtain ⟨c,d',eq⟩ := g
    rw [← ea,← eb] at eq
    by_cases t : x∈T
    · obtain ⟨height,atx⟩ := model.2 x t
      let w := neutral (P x)
      have z : val (List.range k) N u w=(x:Rat) := (neutral_val ..).trans atx
      have bound := neutral_paths (List.range k) u (Extra T l).length height nn
      have cap : M+M < 2^(L+1) := by
        have p0 := Tight.budget_light (Nat.zero_le k) rows
        simp only [Nat.pow_zero,Nat.mul_one] at p0
        omega
      have st := stable_plan prev old model m nn posL cap le clean
      have src := st.output ha hb t (good _ ha) (good _ hb) (odd _ List.mem_cons_self) gate
      obtain ⟨shift,H⟩ := rate.output List.nodup_range pa pb bound
        (Tight.budget_light le rows) c d' s
        (src.imp (fun p => p.marker le) (fun p => p.marker le)) (eq.trans z.symm)
      have nb : Paths (List.range k) N L u w (Extra T (x::l)).length
          (M*2^(Extra T (x::l)).length) := by
        rw [count_earlier,ite_eq_left t,Nat.add_zero]
        exact bound.mono (Nat.le_refl _) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      obtain ⟨nz,next⟩ := d.extend pos nb z (fun _ => rfl) rfl
      exact ⟨_,.step f ia ib (c.signed s) (d'.signed s) H nz,by simp [len],next⟩
    rw [ite_eq_right t] at h
    have mh : (Extra T l).length∈List.range k := List.mem_range.mpr h
    obtain ⟨w,pw,ew,g0⟩ := Tight.build_aux List.nodup_range mh pa pb c d' q v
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
    (factor_pos k)) large
  have odd : ∀ x∈l, IsOdd x := fun x hx => (c.good x hx).2
  have ready : ∃ G, Formal G ∧ G.length=l.length+1 ∧
      Tight.Ready (List.range k) N M (mark k M) u q v P T l G := by
    rcases h with full|⟨clean,restricted⟩
    · exact Tight.lift_plan p odd model m enough Nat.lt_log2_self l0 full
    · exact restricted_lift_plan p odd model m enough Nat.lt_log2_self
        (mark_pos k m) clean l0 restricted
  obtain ⟨G,f,len,d⟩ := ready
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

end Breakpoint.Sharper
