import FsCut

/- The residual assumptions quantify over bounded lists of finite
   vectors only. There are no shifts or integer circuits among them. -/
namespace FiniteShift
open RootThree Breakpoint
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

variable {p : Nat} [NeZero p] {q z : Int} {N M k : Nat}
    {B T : V} {Z : List PolyZ} {goal : PolyZ}

/-- Numeric labels described, in the same order, by formal polynomials. -/
inductive Rows (N M : Nat) : V → List PolyZ → Prop
  | nil : Rows N M [] []
  | cons {x : Int} {w : PolyZ} {l : V} {b : List PolyZ}
      (bound : Height w M) (val : atN w N=(x:Rat))
      (tail : Rows N M l b) : Rows N M (x::l) (w::b)

theorem Rows.dictionary (r : Rows N M T Z) (nd : (1::T).Nodup) :
    ∃ P : Int→PolyZ, Table P T N M ∧ T.map P=Z := by
  induction r with
  | nil => exact ⟨fun _=>[], by simp [Table],rfl⟩
  | @cons x w l b bound val tail ih =>
    obtain ⟨one,no⟩:=List.nodup_cons.mp nd
    obtain ⟨fresh,dl⟩:=List.nodup_cons.mp no
    have d0 : (1::l).Nodup :=
      List.nodup_cons.mpr ⟨fun h=>one (List.mem_cons_of_mem _ h),dl⟩
    obtain ⟨P,ok,eq⟩:=ih d0
    let Q:=fun y:Int=>if y=x then w else P y
    have keep (y : Int) (m : y∈l) : Q y=P y := by
      have e : y≠x := by intro h; exact fresh (h ▸ m)
      simp [Q,e]
    refine ⟨Q,⟨one,?_⟩,?_⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|h
      · simp only [Q,↓reduceIte]
        exact ⟨bound,val⟩
      rw [keep y h]
      exact ok.2 y h
    rw [List.map_cons,List.map_congr_left keep,eq]
    simp [Q]

theorem inverse_of_table (q : Int) (n : q%(p:Int)≠0)
    (cert : ∀ i : Fin p, i.val≠0 → ∃ j : Fin p, (j.val:Int)*i.val%p=1%(p:Int)) :
    ∃ α, Inv p α q := by
  have h : (rem p q).val≠0 := by
    intro e
    have v:=rem_val (p:=p) q
    rw [e] at v
    exact n (by omega)
  obtain ⟨j,hj⟩:=cert _ h
  rw [rem_val] at hj
  refine ⟨j.val,?_⟩
  unfold Inv
  rw [Int.mul_emod (j.val:Int) (q%(p:Int)), Int.emod_emod, ←Int.mul_emod] at hj
  exact hj

theorem one_prime (n : q≠0) (b : q.natAbs≤384) :
    (∃ α, Inv 43 α q) ∨ (∃ α, Inv 53 α q) := by
  have cases : q%43≠0 ∨ q%53≠0 := by omega
  rcases cases with t|t
  · exact .inl (inverse_of_table (p:=43) q t (by decide))
  exact .inr (inverse_of_table (p:=53) q t (by decide))

def Excluded (p : Nat) [NeZero p] (e budget : Nat)
    (bank : List PolyZ) (goal : PolyZ) : Prop :=
  ¬ Witness (origin p::bank.map (image p e)) (image p e goal) budget

theorem exclude_formal (p : Nat) [NeZero p] {G : Cells} {P : Int→PolyZ}
    (finite : Excluded p (N%2) (k+1) Z goal)
    (inv : ∃ α, Inv p α q)
    (nd : (z::B).Nodup) (model : Table P (z::B) N M)
    (words : (z::B).map P=goal::Z)
    (tree : Formal G) (len : G.length≤(z::B).length+k+1)
    (covered : ∀ x∈z::B, lifted (P x) N q ∈ G) : False := by
  obtain ⟨α,h⟩:=inv
  have w:=projected_witness tree h nd model len covered
  obtain ⟨a,b⟩:=List.cons.inj words
  apply finite
  rw [←a,←b,List.map_map]
  exact w

/-- Unrestricted circuit lower bound conditional only on two finite
    shift problems, for any target list admitted by the lift theorem. -/
theorem finite_lower (nd : (1::z::B).Nodup) (pres : Rows N M (z::B) (goal::Z))
    (m : 1≤M) (large : onset k M<N) (size_ok : size k≤384)
    (c43 : Excluded 43 (N%2) (k+1) Z goal)
    (c53 : Excluded 53 (N%2) (k+1) Z goal) :
    ¬ FreeCut.Cost (z::B) ((z::B).length+k) := by
  intro c
  obtain ⟨P,model,words⟩:=pres.dictionary nd
  have d:=(List.nodup_cons.mp nd).2
  obtain ⟨q,n,b,G,f,len,covers⟩:=lift_cost c d model m large
  rcases one_prime n (Nat.le_trans b size_ok) with inv|inv
  · exact exclude_formal 43 c43 inv d model words f len covers
  exact exclude_formal 53 c53 inv d model words f len covers

#print axioms one_prime
#print axioms finite_lower
end FiniteShift
