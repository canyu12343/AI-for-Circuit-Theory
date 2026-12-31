import QfFour

/- The actual optimum. We first prove feasibility and a lower bound by
   target count. This avoids any convention about empty feasible sets. -/
namespace Breakpoint
open Gap
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
variable {W : List PolyZ} {N N' M i j k n : Nat} {A B : PolyZ→Int} {T l : List Int}

/-- Appending successive odd numbers is enough for existence. -/
theorem extend_odd (r : Circuit l) (n : Nat) :
    ∃ m, Circuit m ∧ l⊆m ∧ 2*(n:Int)+1∈1::m := by
  induction n with
  | zero => exact ⟨l,r,List.Subset.refl _,by simp⟩
  | succ n ih =>
    obtain ⟨m,c,s,h⟩:=ih
    have g : Gate 1 (2*(n:Int)+1) (2*((n+1:Nat):Int)+1) :=
      .inl ⟨1,Nat.le_refl _,.inr (.inr (by simp;omega))⟩
    exact ⟨_,.push c List.mem_cons_self h g (by omega) ⟨_,rfl⟩,
      List.subset_cons_of_subset _ s,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem realizable (valid : ∀ a∈T,0<a ∧ IsOdd a) :
    ∃ l, Circuit l ∧ Outputs T l := by
  induction T with
  | nil => exact ⟨[],.root,by intro x h;simp at h⟩
  | cons x T ih =>
    obtain ⟨l,r,o⟩:=ih (fun _ m=>valid _ (List.mem_cons_of_mem _ m))
    obtain ⟨p,u,e⟩:=valid _ List.mem_cons_self
    obtain ⟨m,c,s,h⟩:=extend_odd r u.toNat
    refine ⟨m,c,?_⟩
    intro y v
    rcases List.mem_cons.mp v with rfl|v
    · rwa [show y=2*(u.toNat:Int)+1 by omega]
    exact List.cons_subset_cons _ s (o _ v)

theorem least_attained {P : Nat→Prop} (e : ∃ k,P k) :
    ∃ k,P k ∧ ∀ t,P t→k≤t := by
  obtain ⟨k,h⟩:=e
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller:∃ t,t<k ∧ P t
    · obtain ⟨t,a,u⟩:=smaller
      exact ih t a u
    exact ⟨k,h,fun t v=>Nat.le_of_not_gt (fun p=>smaller ⟨t,p,v⟩)⟩

def minimum (T : List Int) : Nat :=
  if ex : ∃ k,FreeCut.Cost T k then Classical.choose (least_attained ex) else 0

def extra (W : List PolyZ) (A : PolyZ→Int) : Nat := minimum (W.map A)-W.length

theorem Valid.cost (h : Valid W N A) (n : Nat) :
    FreeCut.Cost (W.map A) n ↔ minimum (W.map A) ≤ n := by
  obtain ⟨l,c,o⟩:=realizable h.good
  have ex : ∃ k,FreeCut.Cost (W.map A) k:=⟨_,l,c,o,Nat.le_refl _⟩
  rw [minimum,dite_eq_left ex]
  obtain ⟨u,v⟩:=Classical.choose_spec (least_attained ex)
  exact ⟨v n, fun z=>Project.shrink u z⟩

theorem Valid.minimum_eq (h : Valid W N A) :
    minimum (W.map A)=W.length+extra W A := by
  obtain ⟨l,_,o,w⟩:=(h.cost _).mpr (Nat.le_refl _)
  have one : 1∉W.map A:=by
    intro in1
    obtain ⟨x,hx,eq⟩:=List.mem_map.mp in1
    have:=h.positive x hx
    omega
  have t:=count_extra h.distinct one o
  rw [List.length_map] at t
  unfold extra
  omega

theorem Valid.demand (h : Valid W N A) (k : Nat) :
    Breakpoint.demand W A k ↔ extra W A ≤ k := by
  rw [Breakpoint.demand,h.cost,h.minimum_eq]
  omega

theorem cutMark_mono (h : i≤j) (M : Nat) : cutMark i M≤cutMark j M := by
  have z:=Nat.sub_le_sub_right (Nat.mul_le_mul_left M
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ h)) 1)) 1
  unfold cutMark
  by_cases a:M*(2^(i+1)+1)-1=0
  · rw [a];simp
  exact Nat.succ_le_succ (Nat.le_of_lt_succ ((Nat.log2_lt a).mpr
    (Nat.lt_of_le_of_lt z Nat.lt_log2_self)))

theorem onset_mono (h : i≤j) (M : Nat) : onset i M≤onset j M :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.mul_le_mul_left _ (cutMark_mono h M)))
    (size_mono h)

#print axioms Valid.minimum_eq
#print axioms Valid.demand
end
end Breakpoint
