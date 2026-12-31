import SkPick
namespace Single.Board
open Plus
variable {B : Board} {t vs : List Nat} {gap : Nat → Nat}

/-- Split off one shifted copy of a selected two-leaf pattern per edge. -/
theorem select_pairs (slot : B.Slots t gap) (g : B.Good t) (h : B.Covers t vs) :
    ∃ picked : List Seed, picked.length = B.count t ∧
    (∀ s ∈ picked, s.gap ∈ vs.map gap) ∧ ∃ u, t.Perm (expand picked ++ u) := by
  classical
  let xs := t.filter B.anchor
  have hv (x : Nat) (m : x ∈ xs) : ∃ v ∈ vs, B.hit x v := by
    obtain ⟨mt,ha⟩ := List.mem_filter.mp m
    exact h x mt ha
  let v := fun x => if m : x ∈ xs then (hv x m).choose else 0
  have hit (x : Nat) (m : x ∈ xs) : v x ∈ vs ∧ B.hit x (v x) := by
    simp only [v,dite_eq_left m]
    exact (hv x m).choose_spec
  let f := fun x => gap (v x)
  have mate (x : Nat) (m : x ∈ xs) : x + f x ∈ t ∧ B.anchor (x+f x) = false := by
    obtain ⟨mt,ha⟩ := List.mem_filter.mp m
    exact slot.mate x mt ha _ (hit x m).2
  have apart (x : Nat) (m : x ∈ xs) (y : Nat) (e : y ∈ xs) :
      x+f x = y+f y → x = y := by
    obtain ⟨mx,hx⟩ := List.mem_filter.mp m
    obtain ⟨my,hy⟩ := List.mem_filter.mp e
    exact slot.apart x mx hx y my hy _ _ (hit x m).2 (hit y e).2
  have side : ∀ x ∈ xs, x+f x ∉ xs := by
    intro x m s
    have z := (List.mem_filter.mp s).2
    rw [(mate x m).2] at z
    contradiction
  let p : List Seed := xs.map fun x => ⟨x, f x⟩
  have nd : xs.Nodup := g.1.filter _
  have sub : expand p ⊆ t := by
    intro y m
    obtain ⟨s,w,a⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp w
    simp only [Seed.bits,List.mem_cons,List.mem_nil_iff,or_false] at a
    rcases a with rfl | rfl
    · exact (List.mem_filter.mp mx).1
    · exact (mate x mx).1
  refine ⟨p,by simp [p,xs,count],?_,remove_many (pick_distinct nd f side apart) sub⟩
  intro s w
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp w
  exact List.mem_map.mpr ⟨_,(hit x mx).1,rfl⟩

theorem upper {k : Nat} (slot : B.Slots t gap)
    (g : B.Good t) (zero : 0 ∈ t) (len : t.length = 2^(k+1)) (h : B.Covers t vs) :
    ∃ n, t.length + vs.length = 1 + B.count t + n ∧
      ∃ c : Circuit n, Synchronous c ∧ Ready c (k+1) (ds t) := by
  obtain ⟨p,l,hp,u,hu⟩ := select_pairs slot g h
  have lp := hu.length_eq
  rw [List.length_append,expand_len,l] at lp
  have size : u.length = 2*(2^k-B.count t) := by
    rw [Nat.pow_succ] at len
    omega
  obtain ⟨r,hr⟩ := pair_rest size
  have rep : t.Perm (expand (p++r)) := by
    rw [expand,List.flatMap_append]
    exact hu.trans (hr.append_left _)
  let gaps := vs.map gap ++ r.map Seed.gap
  have avail : ∀ s ∈ p++r, s.gap ∈ gaps := by
    intro s m
    rcases List.mem_append.mp m with a | a
    · exact List.mem_append_left _ (hp _ a)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨s,a,rfl⟩)
  obtain ⟨n,d,w⟩ := assemble zero len rep avail
  have b := rep.length_eq
  rw [expand_len,List.length_append] at b
  simp only [gaps,List.length_append,List.length_map] at d
  exact ⟨n,by omega,w⟩

#print axioms select_pairs
#print axioms upper
end Single.Board
