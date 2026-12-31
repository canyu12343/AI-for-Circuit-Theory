import LinearGap
/- The straight-line graph semantics. A list is in reverse topological order.
The single input 1 is implicit. Repeated labels and repeated parents are permitted. -/
namespace Gap

inductive Circuit : List Int → Prop where
  | root : Circuit []
  | push {a b x : Int} {l : List Int} (prev : Circuit l) (ha : a ∈ 1::l)
      (hb : b ∈ 1::l) (gate : Gate a b x) (pos : 0<x) (odd : IsOdd x) : Circuit (x::l)

def Fits (w : Nat) (l : List Int) : Prop := ∀ a ∈ l, a<2^w
def Outputs (T l : List Int) : Prop := ∀ t ∈ T, t ∈ 1::l

theorem Circuit.good {l : List Int} (c : Circuit l) : ∀ a ∈ l, 0<a ∧ IsOdd a := by
  induction c with
  | root => simp
  | push _ _ _ _ pos odd ih => exact List.forall_mem_cons.mpr ⟨⟨pos,odd⟩,ih⟩

theorem Circuit.first {l : List Int} (c : Circuit l) (ne : l≠[]) : ∃ x ∈ l, Gate 1 1 x := by
  induction c with
  | root => exact (ne rfl).elim
  | @push a b x l prev ha hb gate pos odd ih =>
    by_cases e : l=[]
    · subst l
      simp only [List.mem_singleton] at ha hb
      rw [ha,hb] at gate
      exact ⟨x,List.mem_cons_self,gate⟩
    obtain ⟨t,ht,gt⟩ := ih e
    exact ⟨t,List.mem_cons.mpr (.inr ht),gt⟩

/-- Use the first occurrence even if the original circuit repeated labels. -/
theorem Circuit.source {l : List Int} (c : Circuit l) {t : Int} (ne : t≠1) (ht : t∈l) :
    ∃ a ∈ 1::l, ∃ b ∈ 1::l, a≠t ∧ b≠t ∧ Gate a b t := by
  induction c with
  | root => exact (List.not_mem_nil ht).elim
  | @push a b x l prev ha hb gate pos odd ih =>
    have ext : ∀ y ∈ 1::l, y ∈ 1::x::l := by
      intro y hy
      simp only [List.mem_cons] at *
      exact hy.imp_right (fun h => .inr h)
    by_cases old : t∈l
    · obtain ⟨u,hu,v,hv,un,vn,g⟩ := ih old
      exact ⟨u,ext u hu,v,ext v hv,un,vn,g⟩
    · have e := (List.mem_cons.mp ht).resolve_right old
      have na : a≠t := by intro h; rw [h] at ha; exact old ((List.mem_cons.mp ha).resolve_left ne)
      have nb : b≠t := by intro h; rw [h] at hb; exact old ((List.mem_cons.mp hb).resolve_left ne)
      rw [← e] at gate
      exact ⟨a,ext a ha,b,ext b hb,na,nb,gate⟩

theorem mapped_distinct {α β : Type} {l : List α} (nd : l.Nodup) (f : α → β)
    (hf : ∀ i j, f i=f j → i=j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨nx,nd'⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih nd'⟩
    intro hx
    obtain ⟨j,hj,e⟩ := List.mem_map.mp hx
    rw [hf _ _ e] at hj
    exact nx hj

theorem distinct_targets {M : Int} {R : List Nat} (nd : R.Nodup) :
    (R.map (target M)).Nodup := by
  apply mapped_distinct nd
  intro i j e
  unfold target at e
  exact pow_eq (by omega : (2:Int)^i=2^j)

def Extra (T l : List Int) := l.filter (fun a => decide (a ∉ T))

theorem count_extra {T l : List Int} (nd : T.Nodup) (no1 : 1 ∉ T) (out : Outputs T l) :
    T.length + (Extra T l).length ≤ l.length := by
  let hits := fun l : List Int => l.filter (fun a => decide (a ∈ T))
  have split : ∀ m : List Int, (hits m).length + (Extra T m).length = m.length := by
    intro m
    induction m with
    | nil => simp [hits,Extra]
    | cons a m ih =>
      by_cases ha : a ∈ T <;> simp [hits,Extra,ha] at * <;> omega
  have sub : T ⊆ hits l := by
    intro t ht
    have ne : t≠1 := fun h => no1 (h ▸ ht)
    exact List.mem_filter.mpr ⟨(List.mem_cons.mp (out t ht)).resolve_left ne,by simp [ht]⟩
  have := nd.length_le_of_subset sub
  have := split l
  omega

theorem circuit_lower {M : Int} {l : List Int} {R : List Nat}
    (even : ∃ x, M=2*x) (gt : 1<M) (nd : R.Nodup)
    (low : ∀ r ∈ R, 2 ≤ r) (exps : ∀ r ∈ R, Exp r)
    (large : ∀ r ∈ R, Big M (target M r)) (no1 : 1 ∉ R.map (target M))
    (c : Circuit l) (fit : ∀ a ∈ l, a<M) (out : Outputs (R.map (target M)) l) :
    16*R.length ≤ 15*l.length+15 := by
  let T := R.map (target M)
  let H := 1::Extra T l
  have good : ∀ a ∈ H, Good M a := by
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · rw [h]
      exact ⟨by decide,gt,one_odd⟩
    · have hl := (List.mem_filter.mp h).1
      exact ⟨(c.good _ hl).1,fit _ hl,(c.good _ hl).2⟩
  have rh : Realizes M H R := by
    intro r hr
    have nt : target M r ≠ 1 := by
      intro e
      exact no1 (List.mem_map.mpr ⟨r,hr,e⟩)
    have ht := (List.mem_cons.mp (out _ (List.mem_map_of_mem hr))).resolve_left nt
    obtain ⟨a,ha,b,hb,na,nb,g⟩ := c.source nt ht
    have avail : ∀ y ∈ 1::l, y≠target M r → Available M H R r y := by
      intro y hy ny
      rcases List.mem_cons.mp hy with h|h
      · exact .inl (List.mem_cons.mpr (.inl h))
      by_cases old : y∈T
      · obtain ⟨s,hs,e⟩ := List.mem_map.mp old
        exact .inr ⟨s,hs,fun eq => ny (by rw [← eq,e]),e.symm⟩
      · exact .inl (List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨h,by simp [old]⟩)))
    exact ⟨a,b,avail _ ha na,avail _ hb nb,g⟩
  have hl := linear M H R even good nd low exps large rh
  have count := count_extra (distinct_targets nd) no1 out
  simp only [List.length_map] at count
  simp only [H,T,List.length_cons] at hl
  omega

#print axioms circuit_lower
end Gap
