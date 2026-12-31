import Mixed
/- A uniform linear lower bound for the auxiliary labels of any realizing DAG.
No restriction is imposed on how the non-target auxiliary labels were obtained. -/
namespace Gap

theorem sum_not_pow {i j k : Nat} (lt : i<j)
    (e : (2:Int)^i+2^j=2^k) : False := by
  have h := (fact_pos_plus lt).2
  rw [e,(fact_pow _).2] at h
  have p : (0:Int)<2^(j-i) := Int.pow_pos (by decide)
  omega

theorem target_twice {M : Int} {r s u : Nat}
    (e : 2*target M r=target M s+target M u) : r=s ∧ r=u := by
  have h : (2:Int)^s+2^u=2^(r+1) := by unfold target at e; rw [Int.pow_succ]; omega
  by_cases lt : s<u
  · exact (sum_not_pow lt h).elim
  by_cases gt : u<s
  · exact (sum_not_pow gt ((Int.add_comm _ _).trans h)).elim
  have eq : (2:Int)^r=2^s := by rw [Int.pow_succ] at h; rw [show u=s by omega] at h; omega
  have := pow_eq eq
  omega

theorem targets_only {M : Int} {r s u : Nat} (br : Big M (target M r))
    (bs : Big M (target M s)) (bu : Big M (target M u))
    (g : Gate (target M s) (target M u) (target M r)) : r=s := by
  have gr : 0<target M r ∧ target M r<M := by unfold Big at br;omega
  have gs : 0<target M s ∧ target M s<M := by unfold Big at bs;omega
  have gu : 0<target M u ∧ target M u<M := by unfold Big at bu;omega
  rcases g with h|h|h
  · exact (target_twice (h.big bs gu gr)).2.symm
  · obtain ⟨us,ur⟩ := target_twice (h.big bu gs gr)
    omega
  · exact (target_twice (h.big br gs gu)).1

theorem covered_aux (M : Int) (H : List Int) (good : ∀ a ∈ H, Good M a) :
    ∃ L : List Nat, L.length ≤ 9*H.length ∧
      ∀ a ∈ H, ∀ b ∈ H, ∀ r : Nat, Exp r → Big M (target M r) →
      Gate a b (target M r) → r ∈ L := by
  obtain ⟨V,D,hV,hD,cov⟩ := auxiliary_cover M H good
  obtain ⟨P,hP,hC⟩ := power_sumset V D
  let Cs := H.map (fun a => M+1-a)
  obtain ⟨Q,hQ,hL⟩ := power_sumset Cs Cs
  let L := P.map (fun i => (2:Nat)^i) ++ Q.map (fun j => j-1)
  have main : ∀ a ∈ H, ∀ b ∈ H, ∀ r : Nat, Exp r →
       Sc a b (target M r) → r ∈ L := by
    intro a ha b hb r hr h
    obtain ⟨v,hv,d,hd,e⟩ := cov a ha b hb r h
    obtain ⟨i,hi⟩ := hr
    rw [hi,Int.natCast_pow] at e
    have hpi := hC v hv d hd i e
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,hpi,hi.symm⟩))
  refine ⟨L,?_,?_⟩
  · simp [L]
    simp [Cs] at hQ
    omega
  intro a ha b hb r er br g
  rcases g with g|g|g
  · exact main a ha b hb r er g
  · exact main b hb a ha r er g
  · have eq := g.big br ⟨(good _ ha).1,(good _ ha).2.1⟩ ⟨(good _ hb).1,(good _ hb).2.1⟩
    unfold target at eq
    have e : M+1-a+(M+1-b)=2^(r+1) := by rw [Int.pow_succ]; omega
    have hrq := hL _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) (r+1) e
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r+1,hrq,by omega⟩))

def Available (M : Int) (H : List Int) (R : List Nat) (r : Nat) (a : Int) : Prop :=
  a ∈ H ∨ ∃ s ∈ R, s≠r ∧ a=target M s

def Realizes (M : Int) (H : List Int) (R : List Nat) : Prop :=
  ∀ r ∈ R, ∃ a b, Available M H R r a ∧ Available M H R r b ∧ Gate a b (target M r)

/-- Even an over-relaxed realization that permits circular dependencies between
distinct targets requires linearly many non-target labels, counting the root. -/
theorem linear (M : Int) (H : List Int) (R : List Nat)
    (even : ∃ x, M=2*x) (good : ∀ a ∈ H, Good M a) (distinct : R.Nodup)
    (low : ∀ r ∈ R, 2 ≤ r) (exps : ∀ r ∈ R, Exp r)
    (large : ∀ r ∈ R, Big M (target M r)) (done : Realizes M H R) :
    R.length ≤ 15*H.length := by
  obtain ⟨A,hA,ac⟩ := covered_aux M H good
  let B := H.flatMap (mixedLabels M)
  have hB : B.length = 6*H.length := by
    suffices ∀ l : List Int, (l.flatMap (mixedLabels M)).length=6*l.length from this H
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      have six : (mixedLabels M a).length=6 := rfl
      omega
  have mix : ∀ r ∈ R, ∀ a ∈ H, ∀ s ∈ R, s≠r →
      Gate a (target M s) (target M r) → r ∈ A ++ B := by
    intro r hr a ha s hs ne gate
    have hm := mixed_gate even (good _ ha) (low _ hr) (low _ hs)
      (Ne.symm ne) (exps _ hr) (exps _ hs) (large _ hr) (large _ hs) gate
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨_,ha,hm⟩))
  have sub : R ⊆ A ++ B := by
    intro r hr
    obtain ⟨a,b,ha,hb,gate⟩ := done r hr
    rcases ha with ha|⟨s,hs,ns,rfl⟩
    · rcases hb with hb|⟨u,hu,nu,rfl⟩
      · exact List.mem_append.mpr (.inl (ac a ha b hb r (exps r hr) (large r hr) gate))
      · exact mix r hr a ha u hu nu gate
    · rcases hb with hb|⟨u,hu,nu,rfl⟩
      · exact mix r hr b hb s hs ns gate.swap
      · exact (ns (targets_only (large _ hr) (large _ hs) (large _ hu) gate).symm).elim
  have bound := distinct.length_le_of_subset sub
  rw [List.length_append] at bound
  omega

#print axioms linear
end Gap
