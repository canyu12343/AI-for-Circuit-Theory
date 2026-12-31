import DualDrop

/- If both large nodes have the same unique pair of small endpoints,
that pair is known when the first large node appears. Mixed uses can
now be replaced without creating either large node. -/
namespace Safe.Dual
open Gap
variable {M J H a b c d t : Int} {l m : List Int}

def Big (J H x : Int) := x=H ∨ x=J

structure Rule (M J H a b : Int) : Prop where
  bounds : M≤J ∧ J<H
  unique : ∀ c d, Small M c → Small M d → (Gate c d H ∨ Gate c d J) → Same a b c d
  bridge : ∀ z, Small M z → Gate H J z → z=a ∨ z=b ∨ Gate a a z ∨ Gate b b z

theorem Rule.large (r : Rule M J H a b) (bg : Big J H t) : M≤t := by
  have := r.bounds
  unfold Big at bg;omega

theorem Rule.first (r : Rule M J H a b) (sc : Small M c) (sd : Small M d)
    (bt : Big J H t) (g : Gate c d t) : Same a b c d := by
  refine r.unique c d sc sd ?_
  rcases bt with e|e
  · exact .inl (e ▸ g)
  exact .inr (e ▸ g)

theorem partition (dom : Domain M J H l) (hx : t∈1::l) :
    Small M t ∨ Big J H t := by
  by_cases e : t=H
  · exact .inr (.inl e)
  rcases (dom _ hx e).2 with s|eq
  · exact .inl s
  exact .inr (.inr eq)

structure Cleared (M J H a b : Int) (l m : List Int) : Prop where
  circuit : Circuit m
  low : ∀ v∈m, v<M
  length : m.length≤l.length
  retain : ∀ v∈1::l, Small M v → v∈1::m
  known : ∀ v∈1::l, Big J H v → a∈1::m ∧ b∈1::m

theorem Cleared.above (r : Rule M J H a b) (rec₀ : Cleared M J H a b l m)
    (dom : Domain M J H l) (mc : c∈1::l) (md : d∈1::l)
    (bt : Big J H t) (g : Gate c d t) :
    Cleared M J H a b (t::l) m := by
  have known : a∈1::m ∧ b∈1::m := by
    rcases partition dom mc with sc|bc
    · rcases partition dom md with sd|bd
      · have a₁ := rec₀.retain _ mc sc
        have b₁ := rec₀.retain _ md sd
        rcases r.first sc sd bt g with ⟨ea,eb⟩|⟨ea,eb⟩
        · exact ⟨ea.symm ▸ a₁,eb.symm ▸ b₁⟩
        · exact ⟨ea.symm ▸ b₁,eb.symm ▸ a₁⟩
      exact rec₀.known _ md bd
    exact rec₀.known _ mc bc
  refine ⟨rec₀.circuit,rec₀.low,by have := rec₀.length;rw [List.length_cons];omega,
    ?_,fun _ _ _ => known⟩
  intro v hv vs
  have := r.large bt
  have := vs.2.1
  exact rec₀.retain v (back hv (by omega)) vs

def Next (m : List Int) (t : Int) :=
  t∈1::m ∨ ∃ a∈1::m, ∃ b∈1::m, Gate a b t

theorem Rule.mixed (r : Rule M J H a b) (known : a∈1::m ∧ b∈1::m)
    (bc : Big J H c) (sd : Small M d) (st : Small M t) (g : Gate c d t) :
    Next m t := by
  left
  rcases r.first st sd bc (rev g) with ⟨e,_⟩|⟨_,e⟩
  · exact e ▸ known.1
  exact e ▸ known.2

theorem Rule.both (r : Rule M J H a b) (known : a∈1::m ∧ b∈1::m)
    (bc : Big J H c) (bd : Big J H d) (oc : IsOdd c)
    (st : Small M t) (g : Gate c d t) : Next m t := by
  have ne : c≠d := by
    intro e
    subst d
    exact twice_impossible st.1 st.2.2 (Int.lt_of_lt_of_le st.2.1 (r.large bc)) oc g
  have mixed : Gate H J t := by
    rcases bc with ec|ec <;> rcases bd with ed|ed
    · omega
    · rwa [ec,ed] at g
    · exact Gate.swap (by rwa [ec,ed] at g)
    · omega
  rcases r.bridge t st mixed with ta|tb|aa|bb
  · exact .inl (ta.symm ▸ known.1)
  · exact .inl (tb.symm ▸ known.2)
  · exact .inr ⟨a,known.1,a,known.1,aa⟩
  exact .inr ⟨b,known.2,b,known.2,bb⟩

theorem Cleared.next (r : Rule M J H a b) (rec₀ : Cleared M J H a b l m)
    (dom : Domain M J H l) (cl : Circuit l) (mc : c∈1::l) (md : d∈1::l)
    (st : Small M t) (g : Gate c d t) : Next m t := by
  rcases partition dom mc with sc|bc <;> rcases partition dom md with sd|bd
  · exact .inr ⟨c,rec₀.retain _ mc sc,d,rec₀.retain _ md sd,g⟩
  · exact r.mixed (rec₀.known _ md bd) bd sc st g.swap
  · exact r.mixed (rec₀.known _ mc bc) bc sd st g
  have oc : IsOdd c := by
    rcases List.mem_cons.mp mc with e|h
    · rw [e];exact one_odd
    exact (cl.good c h).2
  exact r.both (rec₀.known _ mc bc) bc bd oc st g

theorem Cleared.below (r : Rule M J H a b) (rec₀ : Cleared M J H a b l m)
    (st : Small M t) (nx : Next m t) : ∃ n, Cleared M J H a b (t::l) n := by
  have old (v : Int) (hv : v∈1::t::l) (bg : Big J H v) : v∈1::l := by
    have := r.large bg
    have := st.2.1
    exact back hv (by omega)
  have len := rec₀.length
  rcases nx with mem|⟨p,hp,q,hq,g⟩
  · refine ⟨m,rec₀.circuit,rec₀.low,by rw [List.length_cons];omega,?_,
      fun v hv bg => rec₀.known v (old v hv bg) bg⟩
    intro v hv vs
    by_cases eq : v=t
    · rwa [eq]
    exact rec₀.retain _ (back hv eq) vs
  refine ⟨t::m,.push rec₀.circuit hp hq g st.1 st.2.2,
    List.forall_mem_cons.mpr ⟨st.2.1,rec₀.low⟩,by simpa using len,?_,?_⟩
  · intro v hv vs
    by_cases eq : v=t
    · simp [eq]
    exact through _ (rec₀.retain _ (back hv eq) vs)
  intro v hv bg
  obtain ⟨hx,hy⟩ := rec₀.known _ (old v hv bg) bg
  exact ⟨through _ hx,through _ hy⟩

theorem clear (r : Rule M J H a b) (one : 1<M) (dom : Domain M J H l) (cl : Circuit l) :
    ∃ m, Cleared M J H a b l m := by
  induction cl with
  | root =>
    refine ⟨[],.root,by simp,Nat.le_refl _,fun _ h _ => h,?_⟩
    intro v hv bg
    have e := List.mem_singleton.mp hv
    have := r.large bg
    omega
  | @push c d t l prev mc md g _ _ ih =>
    obtain ⟨m,rec₀⟩ := ih dom.tail
    rcases partition dom (show t∈1::t::l by simp) with st|bt
    · exact rec₀.below r st (rec₀.next r dom.tail prev mc md st g)
    exact ⟨m,rec₀.above r dom.tail mc md bt g⟩

#print axioms clear
end Safe.Dual
