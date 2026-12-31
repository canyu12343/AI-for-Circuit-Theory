import FgFour
namespace FanIn.Sample
noncomputable section
variable {α β : Type}

theorem pos_summand {xs : List α} {f : α → Int} (h : 0 < tot xs f) :
    ∃ x ∈ xs, 0 < f x := by
  apply Classical.byContradiction
  intro hn
  have hs : tot xs f ≤ tot xs (fun _ => 0) := by
    apply tot_mono
    intro x hx
    have hne : ¬0 < f x := fun ht => hn ⟨x,hx,ht⟩
    omega
  rw [tot_zero] at hs
  omega

def produced (q : Nat) : List (List Nat) → List Nat → Prop
  | [], [] => True
  | ys::zs, r::rs => (∃ y ∈ ys, y < q ∧ r = q-y) ∧ produced q zs rs
  | _, _ => False

theorem produced_info {q : Nat} {zs : List (List Nat)} {rs : List Nat}
    (h : produced q zs rs) : rs.length = zs.length ∧ ∀ r ∈ rs, 0 < r ∧ r ≤ q := by
  induction zs generalizing rs with
  | nil => cases rs <;> simp_all [produced]
  | cons ys zs ih =>
    cases rs with
    | nil => simp [produced] at h
    | cons r rs =>
      obtain ⟨⟨y,_,hy,hr⟩,hv⟩ := h
      obtain ⟨ha,hb⟩ := ih hv
      refine ⟨by simp [ha],?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hs
      · omega
      · exact hb u hs

theorem restore_one {q y : Nat} (hy : y < q) (x : Nat) :
    ((x+y)%q + (q-y))%q = x%q := by
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hy),
      Nat.add_mod_right]

theorem restore {q u : Nat} {zs : List (List Nat)}
    (hz : ∀ ys ∈ zs, ∀ y ∈ ys, y<q) (hu : u ∈ sums zs) (x : Nat) :
    ∃ rs, produced q zs rs ∧ ((x+u)%q+rs.sum)%q = x%q := by
  induction zs generalizing u with
  | nil =>
    simp [sums] at hu
    exact ⟨[],True.intro,by simp [hu]⟩
  | cons ys zs ih =>
    obtain ⟨y,hy,hv⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hv
    have hlt := hz ys (by simp) y hy
    obtain ⟨rs,hp,he⟩ := ih (fun l hl => hz l (by simp[hl])) hm
    refine ⟨(q-y)::rs,⟨⟨y,hy,hlt,rfl⟩,hp⟩,?_⟩
    rw [List.sum_cons, Nat.mod_add_mod, show x+(y+v)+(q-y+rs.sum) =
       x+v+rs.sum+q by omega, Nat.add_mod_right]
    rwa [Nat.mod_add_mod] at he

theorem recover_hit {q x : Nat} {xs : List α} {code : α → Nat}
    {zs : List (List Nat)} (hx : x<q) (hz : ∀ ys ∈ zs, ∀ y ∈ ys, y<q)
    (hh : 0 < hits q xs code zs x (fun _ => True)) :
    ∃ r ∈ xs, ∃ rs, produced q zs rs ∧ (code r + rs.sum)%q = x := by
  obtain ⟨u,hu,hf⟩ := pos_summand hh
  rw [freq_unit] at hf
  obtain ⟨r,hr,hv⟩ := pos_summand hf
  have he : code r % q = (x+u)%q := by
    by_cases ht : code r % q = (x+u)%q
    · exact ht
    · rw [flag_false ht] at hv; omega
  obtain ⟨rs,hp,ht⟩ := restore hz hu x
  refine ⟨r,hr,rs,hp,?_⟩
  rw [← Nat.mod_add_mod, he, ht, Nat.mod_eq_of_lt hx]

theorem realize_target {q t y n c : Nat} {xs : List α} {code : α → Nat}
    {es : List β} {test : β → α → Prop} {w : β → Int} {k : Int}
    {zs : List (List Nat)} {ys : List Nat}
    (ht : t<q) (hz : zs ∈ draws q n c) (hy : ys ∈ samples (List.range q) n)
    (hm : y ∈ ys) (ha : accurate q xs code es test w k zs ((t+y)%q)) :
    ∃ r ∈ xs, ∃ rs, produced q (ys::zs) rs ∧ rs.length=c+1 ∧
      (code r + rs.sum)%q=t := by
  have hh := valid_draw hz
  have hlt := List.mem_range.mp ((samples_mem hy).2 y hm)
  obtain ⟨r,hr,rs,hp,hf⟩ := recover_hit (Nat.mod_lt _ (Nat.zero_lt_of_lt ht))
    (fun l hl => (hh.2 l hl).2) ha.1
  refine ⟨r,hr,(q-y)::rs,⟨⟨y,hm,hlt,rfl⟩,hp⟩,?_,?_⟩
  · simp [hh.1,(produced_info hp).1]
  · rw [List.sum_cons, Nat.add_comm (q-y), ← Nat.add_assoc, ← Nat.mod_add_mod, hf,
      restore_one hlt, Nat.mod_eq_of_lt ht]

end
end FanIn.Sample
