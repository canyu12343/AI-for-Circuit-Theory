import Std

/-! One freely chosen offset per label.  Sort the offsets before
adding the separation stride.  Equal offsets are allowed. -/
namespace FanIn.Separation

abbrev Entry := Nat × Nat
abbrev Code := List Entry

def orders (q : Nat) : Nat → List Code
  | 0 => [[]]
  | n+1 => (List.range q).flatMap fun b =>
        (orders q n).map fun xs => (n,b)::xs

variable {α β : Type}

theorem nodup_image {xs : List α} {f : α → β} (nd : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i=j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨u, hu, eq⟩ := List.mem_map.mp h
      have e := inj u (by simp [hu]) x (by simp) eq
      exact hx (e ▸ hu)
    · exact ih nd fun i hi j hj => inj i (by simp [hi]) j (by simp [hj])

private theorem nodup_collect {xs : List α} {f : α → List β}
    (nd : xs.Nodup)
    (each : ∀ x ∈ xs, (f x).Nodup)
    (uniq : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x=y) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,nd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨each _ (by simp), ih nd (fun y hy => each y (by simp [hy]))
      (fun a ha b hb => uniq a (by simp [ha]) b (by simp [hb])), ?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨y, hy, ha'⟩ := List.mem_flatMap.mp hb
    have e := uniq x (by simp) y (by simp [hy]) a ha ha'
    exact hx (e.symm ▸ hy)

private theorem len_collect (xs : List α) (f : α → List β) (m : Nat)
    (each : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, each x (by simp),
      ih (fun i hi => each i (by simp [hi])), List.length_cons, Nat.succ_mul, Nat.add_comm]

variable {q n : Nat} {xs ys : Code}

theorem orders_size (q n : Nat) : (orders q n).length = q^n := by
  induction n with
  | zero => simp [orders]
  | succ n ih =>
    rw [orders, len_collect _ _ (q^n), List.length_range, Nat.pow_succ, Nat.mul_comm]
    intro b _
    rw [List.length_map, ih]

theorem orders_unique (q n : Nat) : (orders q n).Nodup := by
  induction n with
  | zero => simp [orders]
  | succ n ih =>
    rw [orders]
    apply nodup_collect List.nodup_range
    · intro b _
      exact nodup_image ih (fun _ _ _ _ h => (List.cons.inj h).2)
    · intro b _ b' _ xs hb hb'
      obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hb
      obtain ⟨zs,_,e⟩ := List.mem_map.mp hb'
      exact (congrArg Prod.snd (List.cons.inj e).1).symm

theorem orders_spec (hm : xs ∈ orders q n) :
    (xs.map Prod.fst).Perm (List.range n) ∧ ∀ z ∈ xs, z.1 < n ∧ z.2 < q := by
  induction n generalizing xs with
  | zero =>
    have ex : xs = [] := by simpa [orders] using hm
    simp [ex]
  | succ n ih =>
    rw [orders] at hm
    obtain ⟨b,hr,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hs
    obtain ⟨py,small⟩ := ih hy
    rw [List.range_succ]
    refine ⟨(py.cons n).trans (show ([n] ++ List.range n).Perm (List.range n ++ [n]) from List.perm_append_comm), ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · subst z
      exact ⟨by simp, List.mem_range.mp hr⟩
    · exact ⟨Nat.lt_succ_of_lt (small z e).1, (small z e).2⟩

theorem orders_eq (hx : xs ∈ orders q n) (hy : ys ∈ orders q n)
    (perm : xs.Perm ys) : xs=ys := by
  induction n generalizing xs ys with
  | zero =>
    have ex : xs = [] := by simpa [orders] using hx
    have ey : ys = [] := by simpa [orders] using hy
    rw [ex,ey]
  | succ n ih =>
    rw [orders] at hx hy
    obtain ⟨b,_,hu⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,_,hv⟩ := List.mem_flatMap.mp hy
    obtain ⟨u,hxu,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,hyv,rfl⟩ := List.mem_map.mp hv
    have mem := perm.mem_iff.mp (List.mem_cons_self (a:=(n,b)) (l:=u))
    have eq : b=d := by
      rcases List.mem_cons.mp mem with e|e
      · exact congrArg Prod.snd e
      · exact False.elim (Nat.lt_irrefl n ((orders_spec hyv).2 _ e).1)
    subst d
    rw [ih hxu hyv perm.cons_inv]

def arrange (xs : Code) := xs.mergeSort (fun a b => a.2 ≤ b.2)

theorem arranged (xs : Code) :
    (arrange xs).Perm xs ∧ (arrange xs).Pairwise (fun a b => a.2 ≤ b.2) := by
  refine ⟨List.mergeSort_perm _ _,?_⟩
  have := List.pairwise_mergeSort (le := fun a b : Entry => a.2 ≤ b.2)
    (by simp; intros; omega) (by simp; intros; omega) xs
  simpa [arrange] using this

end FanIn.Separation
