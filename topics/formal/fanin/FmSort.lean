import FtGraph

/-! Select the earliest representative of each distinct paid value,
then put representatives in strictly increasing value order. -/
namespace FanIn.Mixed
open FanIn.Tail

private theorem ordered_support (xs : List Nat) :
    ∃ ys, List.Pairwise (fun a b : Nat => a<b) ys ∧ ∀ x, x∈ys ↔ x∈xs := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,sorted,eq⟩ := ih
    by_cases hit : x∈ys
    · refine ⟨ys,sorted,?_⟩
      intro z
      rw [List.mem_cons,←eq]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ hit) id⟩
    let le := fun a b : Nat => decide (a≤b)
    have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le,decide_eq_true_eq]
      omega
    have total : ∀ a b, (le a b || le b a) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      omega
    have nd : (x::ys).Nodup :=
      List.nodup_cons.mpr ⟨hit,sorted.imp (by intros; omega)⟩
    have sep := (List.mergeSort_perm (x::ys) le).symm.nodup nd
    have weak := List.pairwise_mergeSort trans total (x::ys)
    refine ⟨(x::ys).mergeSort le,(weak.and sep).imp ?_,fun z => ?_⟩
    · simp only [le,decide_eq_true_eq]
      omega
    · rw [List.mem_mergeSort,List.mem_cons,List.mem_cons,eq]

private theorem earliest {net : Graph} {x : Nat} (mem : x∈outputs net) :
    ∃ v∈net, v.value=x ∧ ∀ u∈net, u.value=x → v.time≤u.time := by
  let ts := (net.filter (fun u => decide (u.value=x))).map Gate.time
  have spec (t : Nat) : t∈ts ↔ ∃ u∈net, u.value=x ∧ u.time=t := by
    simp only [ts,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]
  obtain ⟨u,hu,ve⟩ := List.mem_map.mp mem
  have m := (spec _).2 ⟨u,hu,ve,rfl⟩
  cases e : ts.min? with
  | none =>
    rw [List.min?_eq_none_iff.mp e] at m
    simp at m
  | some a =>
    obtain ⟨has,lo⟩ := List.min?_eq_some_iff.mp e
    obtain ⟨v,hv,ev,t⟩ := (spec _).1 has
    subst a
    exact ⟨v,hv,ev,fun w hw eq => lo _ ((spec _).2 ⟨w,hw,eq,rfl⟩)⟩

private theorem representatives (net : Graph) (ys : List Nat) (s : ys ⊆ outputs net) :
    ∃ chain : Graph, chain ⊆ net ∧ outputs chain=ys ∧
      ∀ v∈chain, ∀ u∈net, u.value=v.value → v.time≤u.time := by
  induction ys with
  | nil => exact ⟨[],by simp [outputs]⟩
  | cons y ys ih =>
    obtain ⟨v,hv,val,quick⟩ := earliest (s (List.mem_cons_self ..))
    obtain ⟨rest,sub,eq,old⟩ := ih (fun _ h => s (List.mem_cons_of_mem _ h))
    refine ⟨v::rest,?_,?_,?_⟩
    · intro u hu
      exact (List.mem_cons.mp hu).elim (fun e => e.symm ▸ hv) (fun z => sub z)
    · change v.value :: outputs rest=y::ys
      rw [eq,val]
    · intro w hw u hu same
      rcases List.mem_cons.mp hw with e|h
      · subst w
        exact quick _ hu (same.trans val)
      · exact old w h u hu same

theorem sort_values (net : Graph) :
    ∃ chain : Graph, chain ⊆ net ∧ chain.length≤net.length ∧
      List.Pairwise (fun a b : Nat => a<b) (outputs chain) ∧
      ∀ u∈net, ∃ v∈chain, v.value=u.value ∧ v.time≤u.time := by
  obtain ⟨ys,sorted,both⟩ := ordered_support (outputs net)
  have s : ys ⊆ outputs net := fun _ h => (both _).1 h
  obtain ⟨chain,sub,out,quick⟩ := representatives net ys s
  refine ⟨chain,sub,?_,out.symm ▸ sorted,?_⟩
  · have nd : ys.Nodup := sorted.imp (by intros; omega)
    have p := nd.length_le_of_subset s
    rw [←out] at p
    simpa [outputs] using p
  · intro u hu
    have mem : u.value∈outputs chain := by
      rw [out,both]
      exact List.mem_map.mpr ⟨_,hu,rfl⟩
    obtain ⟨v,hv,e⟩ := List.mem_map.mp mem
    exact ⟨v,hv,e,quick _ hv _ hu e.symm⟩

end FanIn.Mixed
