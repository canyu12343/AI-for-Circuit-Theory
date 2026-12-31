import BcClipped
namespace WordBits
set_option maxHeartbeats 2300000
variable {T:List Int} {a n k w R δ:Nat} {g:Net} {f:Cell→Int}

def Best (w:Nat) (T:List Int) (f:Cell→Int) (g:Net) :=
  Solves g T ∧ Fits g w ∧ ∀h:Net,Solves h T→Fits h w→total f g≤total f h

theorem attain (nonneg:∀l:Net,Solves l T→Fits l w→0≤total f l)
    (can:Solves g T) (fit:Fits g w) : ∃l:Net, Best w T f l := by
  suffices bound:∀u:Nat,∀q:Net,Solves q T→Fits q w→total f q≤u→∃l,Best w T f l from
    bound (total f g).toNat _ can fit (by omega)
  intro u
  induction u with
  | zero=>
    intro q o b small
    exact ⟨q,o,b,fun l c e=>by have:=nonneg l c e;omega⟩
  | succ u ih=>
    intro q o b small
    by_cases better:∃l:Net,Solves l T ∧ Fits l w ∧ total f l<total f q
    · obtain ⟨l,c,e,t⟩:=better
      exact ih l c e (by omega)
    exact ⟨q,o,b,fun l c e=>by
      apply Classical.byContradiction
      intro bad
      exact better ⟨l,c,e,by omega⟩⟩

theorem clips_nn (n δ:Nat) (g:Net) : 0≤total (clipped n δ) g:=by
  induction g with
  | nil=>exact Int.le_refl _
  | cons c g ih=>rw [total_cons];exact Int.add_nonneg (saturated n δ c) ih

theorem safe_unbounded (hn:2≤n) (R:Nat) :
    ∃k:Nat,3≤k ∧ ∀δ:Nat,δ≤1→
      Beats (4*k-2) k R (targets (2*k) k) (clipped n δ) :=
  by
  let k:Nat:=(R+1)*(n+5)
  have ek:(k:Int)=(R+1:Int)*(n+5):=by simp [k]
  have hk:7≤k:=by
    have:=Int.mul_nonneg (show 0≤(R:Int) by omega) (show 0≤(n:Int)+5 by omega)
    rw [Int.add_mul,Int.one_mul] at ek
    omega
  have v:Valid (2*k) k:=⟨by omega,by omega,by omega⟩
  have b:2*k+2*k≤(4*k-2)+2:=by omega
  have d:(R:Int)*improved (2*k) k n < baseline (2*k) k n:=by
    have r:(R:Int)*(n+5)<k:=by rw [Int.add_mul,Int.one_mul] at ek;omega
    have up:improved (2*k) k n≤((k:Int)+1)*(n+5):=by unfold improved;grind
    have bound:=Int.mul_le_mul_of_nonneg_left up (show 0≤(R:Int) by omega)
    rw [Int.mul_left_comm (R:Int)] at bound
    have step:=Int.mul_lt_mul_of_pos_left r (show 0<(k:Int)+1 by omega)
    have rest:(k+1:Int)*k≤baseline (2*k) k n:=by
      have e:=Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤(n:Int)+2*k-1 by omega)
      unfold baseline
      grind
    omega
  refine ⟨k,by omega,?_⟩
  intro δ hd
  obtain ⟨s,g⟩:=both v.large b
  have cost:=long_cost hn v.large (k-1)
  rw [show k-1+1=k by omega] at cost
  have hp:0<total (clipped n δ) (long (2*k) k):=by
    rw [long_clipped hn hd v.large,cost,improved]
    have:=Int.mul_nonneg (show 0≤(k:Int)+1 by omega) (show 0≤(n:Int) by omega)
    rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl <;> omega
  refine ⟨nodup _ _,v.away,count _ _,shape v b,_,_,s.1,s.2.1,s.2.2,g.1,g.2.1,g.2.2,hp,?_⟩
  intro q sol len
  refine ⟨Nat.le_antisymm len (least v sol),?_⟩
  rw [total_perm (f:=clipped n δ) (perm_short v sol len),long_clipped hn hd v.large,cost,
    short_clipped hn hd v.large]
  rcases (show δ=0 ∨ δ=1 by omega) with rfl|rfl
  · simpa using d
  by_cases hr:R=0
  · rw [hr]
    have:=Int.mul_nonneg (show 0≤(k:Int) by omega)
      (show (0:Int)≤(n:Int)+↑(2*k)+k-2 by omega)
    rw [baseline]
    grind
  have :=Int.mul_le_mul_of_nonneg_right (show 1≤(R:Int) by omega) (show 0≤(k:Int)+1 by omega)
  rw [Int.mul_sub]
  simp only [Int.natCast_one,Int.one_mul]
  omega

theorem no_word_optimum (hn:2≤n) (R:Nat) (hr:1≤R) :
    ∃k:Nat,3≤k ∧ ∀δ:Nat,δ≤1→
      (∃l:Net, Best (4*k-2) (targets (2*k) k) (clipped n δ) l) ∧
      ∀l:Net, Best (4*k-2) (targets (2*k) k) (clipped n δ) l →
        k<l.length ∧ ∀q:Net,Solves q (targets (2*k) k)→q.length≤k→
          R*total (clipped n δ) l < total (clipped n δ) q := by
  obtain ⟨k,hk,u⟩:=safe_unbounded hn R
  refine ⟨k,hk,?_⟩
  intro δ hd
  obtain ⟨_,_,_,_,_,g,_,_,_,o,b,_,_,high⟩:=u δ hd
  refine ⟨attain (fun q _ _=>clips_nn n δ q) o b,?_⟩
  intro l best
  have pos:=clips_nn n δ l
  have e:=best.2.2 g o b
  have pr:=Int.mul_le_mul_of_nonneg_left e (show (0:Int)≤R by omega)
  have gr:=Int.mul_le_mul_of_nonneg_right (show (1:Int)≤R by omega) pos
  refine ⟨?_,fun q t m=>Int.lt_of_le_of_lt pr (high q t m).2⟩
  by_cases sm:l.length≤k
  · have:=(high l best.1 sm).2
    omega
  omega

#print axioms safe_unbounded
#print axioms no_word_optimum
end WordBits
