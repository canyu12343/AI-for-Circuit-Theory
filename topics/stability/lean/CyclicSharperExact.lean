import CyclicSharperExactPivot

/-!
The four-helper specialization of the valuation lift, with the
sharp bound for the broad sparse branch.
-/
namespace Breakpoint.Sharper.Exact
open Tight RootThree Gap
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

variable {r : List Nat} {u v : Vec Nat} {q : Int} {N L : Nat}

private structure Trial (r : List Nat) (N L : Nat) (u : Vec Nat) where
  a : Vec Nat
  c : Int
  small : ∀ j ∈ r, -1 ≤ a j ∧ a j ≤ 2
  low : -2*(L:Int) ≤ lin r N u a c
  high : lin r N u a c ≤ (L:Int)
  extra : Sparse r N L u ∨ Mild r L a (lin r N u a c)

private def d (j : Nat) (i : Trial r N L u) := i.a j
private def b (i : Trial r N L u) := -lin r N u i.a i.c

private theorem exceptional (clean : ¬ Sparse r N L u) (i : Trial r N L u) :
    Exceptional Prod.snd (packed b L (r.map d)) (fun t => t.1 i) := by
  constructor
  · intro t m
    rcases List.mem_cons.mp m with rfl|m
    · have l := i.low
      have h := i.high
      dsimp only [b]
      omega
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have := i.small _ hj
      dsimp only [d]
      omega
  rcases i.extra.resolve_left clean with tern|⟨lo,j,wide⟩
  · have big : ∀ t∈packed b L (r.map d), t.2 < (t.1 i).natAbs → t=(b,L) := by
      intro t m bad
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact False.elim (Nat.not_lt_of_le (tern j hj) bad)
    exact fun _ hx _ hy px py => (big _ hx px).trans (big _ hy py).symm
  · have big : ∀ t∈packed b L (r.map d), t.2 < (t.1 i).natAbs → t=(d j,1) := by
      intro t m bad
      rcases List.mem_cons.mp m with rfl|m
      · dsimp only [b] at bad
        omega
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        rw [wide _ hz bad]
    exact fun _ hx _ hy px py => (big _ hx px).trans (big _ hy py).symm

private theorem wmap {I : Type} (a : I → Int) (D : Nat → I) (rs : List Nat) :
    weight a (rs.map D) = weight (fun j => a (D j)) rs := by
  induction rs with
  | nil => rfl
  | cons j rs ih => rw [List.map_cons,weight,weight,ih]

theorem four_rates (u : Vec Nat) (nd : r.Nodup) (len : r.length ≤ 4) (pos : 0 < L)
    (large : 222*L < N) :
    ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box 4 ∧ ∃ v, Rates r N L u q v ∨
      (¬ Sparse r N L u ∧ Restricted r N L u q v) := by
  let D : Nat → Vec (Trial r N L u) := d
  let c := fun (t : Trial r N L u) => -t.c
  let rhsV : Vec (Trial r N L u) := b
  have sm : ∀ x∈r.map D, ∀ i, -1 ≤ x i ∧ x i ≤ 2 := by
    intro x hx i
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact i.small _ hj
  have rhs : ∀ i, -(L:Int) ≤ rhsV i ∧ rhsV i ≤ 2*(L:Int) := by
    intro i
    have a := i.low
    have z := i.high
    unfold rhsV b
    omega
  have sol : Span (r.map D) (fun i => (N:Int)*c i-rhsV i) := by
    have w : (fun i => (N:Int)*c i-rhsV i) = (fun i => dot r (fun j => D j i) u) := by
      funext i
      unfold rhsV b c lin D d
      grind only
    rw [w]
    exact span_dot r D u
  have sz : (r.map D).length ≤ 4 := by simpa using len
  have result : ∃ q : Int, q ≠ 0 ∧ q.natAbs ≤ box 4 ∧ Span (r.map D) (fun i => q*c i) := by
    by_cases had : Sparse r N L u
    · have copy := had
      obtain ⟨a0,c0,small,⟨j,hj,non⟩,low,high,budget⟩ := copy
      let i : Trial r N L u := ⟨a0,c0,small,low,high,Or.inl had⟩
      apply sparse_solve sz sm pos rhs i ⟨D j,List.mem_map.mpr ⟨_,hj,rfl⟩,non⟩ _
        large sol
      rw [wmap]
      change (-lin r N u a0 c0).natAbs + weight a0 r * L ≤ 2 * L
      rw [Int.natAbs_neg]
      exact budget
    · exact solve sz sm (regular_basis sz pos (exceptional had)
        (by rw [show spike (4+1)=194 by decide]; omega)) sol
  obtain ⟨q,n,h,a⟩ := result
  obtain ⟨v,e⟩ := a.extract nd
  refine ⟨q,n,h,v,?_⟩
  have z : ∀ i : Trial r N L u, lin r q v i.a i.c=0 := by
    intro i
    have w := e i
    dsimp only [D,d,c] at w
    unfold lin
    rw [w]
    grind only
  by_cases had : Sparse r N L u
  · exact .inl (fun a c small low high => z ⟨a,c,small,low,high,.inl had⟩)
  · exact .inr ⟨had,fun a c small low high mild => z ⟨a,c,small,low,high,.inr mild⟩⟩


variable {l T : V} {N' M : Nat} {P : Int → PolyZ}

def onset (M : Nat) := 222*mark 4 M
def period := Tight.period 4

theorem four_constants (M : Nat) :
    box 4 = 135 ∧ onset M = 222 * (33*M).log2 := by
  refine ⟨by decide,?_⟩
  rw [onset,mark,Nat.mul_comm M]

theorem lift_graph (c : Circuit l) (out : Outputs T l) (nd : T.Nodup)
    (model : Table P T N M) (m : 1≤M) (large : onset M<N)
    (budget : l.length≤T.length+4) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box 4 ∧ ∃ G : Cells, Formal G ∧ G.length=l.length+1 ∧
      ∀ x∈T, lifted (P x) N q∈G := by
  have le := count_extra nd model.1 out
  have l0 : (Extra T l).length ≤ 4 := by omega
  obtain ⟨u,p⟩ := plan T c
  obtain ⟨q,n,bq,v,h⟩ := four_rates u List.nodup_range
    (by simp : (List.range 4).length≤4) (mark_pos 4 m) large
  have enough : mark 4 M < N := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (by decide : 0<222)) (by rwa [Nat.mul_comm])
  have odd : ∀ x∈l, IsOdd x := fun x hx => (c.good x hx).2
  have ready : ∃ G, Formal G ∧ G.length=l.length+1 ∧
      Tight.Ready (List.range 4) N M (mark 4 M) u q v P T l G := by
    rcases h with full|⟨clean,restricted⟩
    · exact Tight.lift_plan p odd model m enough Nat.lt_log2_self l0 full
    · exact restricted_lift_plan p odd model m enough Nat.lt_log2_self
        (mark_pos 4 m) clean l0 restricted
  obtain ⟨G,f,len,d⟩ := ready
  refine ⟨q,n,bq,G,f,len,?_⟩
  intro x t
  obtain ⟨w,_,_,e,z⟩ := d _ (out _ t)
  rw [z t,neutral_lift] at e
  exact e

theorem lift_cost (c : FreeCut.Cost T (T.length+4)) (nd : T.Nodup)
    (model : Table P T N M) (m : 1≤M) (large : onset M<N) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box 4 ∧ ∃ G : Cells, Formal G ∧ G.length≤T.length+4+1 ∧
      ∀ x∈T, lifted (P x) N q∈G := by
  obtain ⟨l,w,o,len⟩ := c
  obtain ⟨q,hq,bq,G,f,n,t⟩ := lift_graph w o nd model m large len
  exact ⟨q,hq,bq,G,f,by omega,t⟩

variable {W : List PolyZ} {a b : PolyZ → Int}

theorem program (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1≤M) (large : onset M<N) (c : demand W a 4) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box 4 ∧ ∃ G : Cells, Formal G ∧ G.length≤W.length+4+1 ∧
      ∀ p∈W, lifted p N q∈G := by
  obtain ⟨P,ht,hl⟩ := h.lookup bound
  obtain ⟨q,qn,bq,G,f,n,outs⟩ := lift_cost (by simpa only [List.length_map,demand] using c)
    h.distinct ht m large
  refine ⟨q,qn,bq,G,f,by simpa using n,?_⟩
  intro p hp
  specialize outs (a p) (List.mem_map.mpr ⟨_,hp,rfl⟩)
  rwa [hl p hp] at outs

theorem transfer_witness (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1≤M) (large : onset M<N) (c : demand W a 4) :
    ∃ u : Nat, 0<u ∧ u≤box 4 ∧ ∀ N' b, Valid W N' b →
      (u:Int) ∣ (N':Int)-(N:Int) → demand W b 4 := by
  obtain ⟨q,qn,bq,G,f,n,o⟩ := program h bound m large c
  exact ⟨q.natAbs,Int.natAbs_pos.mpr qn,bq,fun _ _ h' d =>
    f.transfer n o h' (Int.natAbs_dvd.mp d)⟩

theorem period_pos : 0 < period := lc_pos _

theorem budget_propagates (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W, Height p M) (m : 1≤M) (large : onset M<N)
    (shift : (period:Int) ∣ (N':Int)-(N:Int)) (c : demand W a 4) : demand W b 4 := by
  obtain ⟨u,p,bq,go⟩ := transfer_witness h bound m large c
  exact go N' b h' (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (lc_cover p bq)) shift)

theorem periodicity (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W, Height p M) (m : 1≤M)
    (large : onset M<N) (large' : onset M<N')
    (shift : (period:Int) ∣ (N':Int)-(N:Int)) : demand W a 4 ↔ demand W b 4 := by
  have rev : (period:Int) ∣ (N:Int)-(N':Int) := by
    rw [← Int.neg_sub]
    exact Int.dvd_neg.mpr shift
  exact ⟨budget_propagates h h' bound m large shift,budget_propagates h' h bound m large' rev⟩

theorem numeric : onset 1 = 1110 ∧ onset 2 = 1332 ∧ onset 3 = 1332 ∧ onset 4 = 1554 := by
  decide

def general_onset (k M : Nat) := if k=4 then onset M else Sharper.onset k M

theorem general_program {k : Nat} (h : Valid W N a) (bound : ∀ p∈W, Height p M)
    (m : 1≤M) (large : general_onset k M<N) (c : demand W a k) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤box k ∧ ∃ G : Cells, Formal G ∧ G.length≤W.length+k+1 ∧
      ∀ p∈W, lifted p N q∈G := by
  unfold general_onset at large
  split at large
  · subst k
    exact program h bound m large c
  exact Sharper.program h bound m large c

end Breakpoint.Sharper.Exact
