import FrEdges
import FaReduce

/-! Expansion and isolation of one original address. The predicate on terms
selects *all* occurrences with the designated value, preserving multiplicities. -/
namespace Fixed.Four.Book

variable {B : Book} {l : List Token} {k : Int} {v : Vertex l} {t : Token} {i : Int}

theorem expand_mem {a : Term} :
    a ∈ B.expand l ↔ ∃ x ∈ l, ∃ j ∈ B.words x.1, x.2.atAddr j = a := by
  simp only [expand,List.mem_flatMap,word,Word.terms,List.mem_map]

private theorem exactly_one {d : List Int} {f : Int → Bool}
    (nd : d.Nodup) (mi : i ∈ d) (eq : ∀ j ∈ d, f j = true ↔ j = i) :
    d.filter f = [i] := by
  induction d with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have ex := eq x List.mem_cons_self
    have tail := fun j m => eq j (List.mem_cons_of_mem x m)
    simp only [List.filter_cons,ex]
    split
    · next h =>
        subst x
        have en : xs.filter f = [] := List.filter_eq_nil_iff.mpr
          (fun j m q => ne ((tail j m).mp q ▸ m))
        rw [en]
    · next h => exact ih nd ((List.mem_cons.mp mi).resolve_left (Ne.symm h)) tail

private theorem select (f : Term → Bool) (g : Token → Bool)
    (mem : ∀ x ∈ l, g x = true → i ∈ B.words x.1)
    (eq : ∀ x ∈ l, ∀ j ∈ B.words x.1, f (x.2.atAddr j) = true ↔ g x = true ∧ j = i) :
    (B.expand l).filter f = (coeffs (l.filter g)).map (fun c => c.atAddr i) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y m => mem y (List.mem_cons_of_mem x m))
      (fun y m => eq y (List.mem_cons_of_mem x m))
    change ((B.word x).terms ++ B.expand xs).filter f = _
    rw [List.filter_append,tail,List.filter_cons]
    change ((B.words x.1).map x.2.atAddr).filter f ++ _ = _
    rw [List.filter_map]
    have key := eq x List.mem_cons_self
    split
    · next h =>
        have hit := exactly_one (f := f ∘ x.2.atAddr) (B.clean x.1)
          (mem x List.mem_cons_self h)
          (fun j m => by simpa [h] using key j m)
        rw [hit]
        rfl
    · next h =>
        have miss : (B.words x.1).filter (f ∘ x.2.atAddr) = [] :=
          List.filter_eq_nil_iff.mpr (fun j m val => h ((key j m).mp val).1)
        rw [miss]
        rfl

private theorem selected_zero {L : List Term} (f : Term → Bool)
    (p : Proper k L) (short : L.length ≤ 128) (z : score k L = 0)
    (closed : ∀ x ∈ L, f x = true → ∀ y ∈ L, near x y → f y = true) :
    score k (L.filter f) = 0 := by
  have e := List.filter_append_perm f L
  have good := (proper_perm e).mpr p
  have small := Nat.le_trans (Nat.le_of_eq e.length_eq) short
  have zero := (score_perm (k := k) e).trans z
  apply (barrier good small zero ?_).1
  intro x mx y my n
  obtain ⟨xm,fx⟩ := List.mem_filter.mp mx
  obtain ⟨ym,fy⟩ := List.mem_filter.mp my
  rw [closed x xm fx y ym n] at fy
  contradiction

/-- Every original address of every surviving token must meet another group. -/
theorem coverage (len : l.length ≤ 6) (reduced : Reduced k l)
    (p : Proper k (coeffs l)) (z : score k (B.expand l) = 0)
    (vt : Own v t) (mi : i ∈ B.words t.1) :
    ∃ w, ∃ j, B.Touch v w i j := by
  classical
  apply Classical.byContradiction
  intro miss
  let g := fun x : Token => decide (Own v x ∧ x.1 = t.1)
  let f := fun a : Term => decide (∃ x, Own v x ∧ x.1 = t.1 ∧ x.2.atAddr i = a)
  have ge (x : Token) : g x = true ↔ Own v x ∧ x.1 = t.1 := by simp [g]
  have fe (a : Term) : f a = true ↔ ∃ x, Own v x ∧ x.1 = t.1 ∧ x.2.atAddr i = a := by simp [f]
  have link {x y : Token} {j : Int} (vx : Own v x) (cx : x.1 = t.1)
      (my : y ∈ l) (mj : j ∈ B.words y.1) (q : near (x.2.atAddr i) (y.2.atAddr j)) :
      Own v y ∧ y.1 = t.1 ∧ j = i := by
    have e : v = vtx my := by
      apply Classical.byContradiction
      exact fun ne => miss ⟨vtx my,j,ne,x,y,vx,Own.vtx my,cx.symm ▸ mi,mj,q⟩
    have vy : Own v y := e.symm ▸ Own.vtx my
    have ji := same_site len vx vy (B := B) ⟨_,mi⟩ ⟨_,mj⟩ q
    exact ⟨vy,B.site y.1 t.1 i (ji.symm ▸ mj) mi,ji.symm⟩
  have closed : ∀ x ∈ B.expand l, f x = true → ∀ y ∈ B.expand l, near x y → f y = true := by
    intro a _ hit b mb
    obtain ⟨x,vx,cx,rfl⟩ := (fe a).mp hit
    obtain ⟨y,my,j,mj,rfl⟩ := expand_mem.mp mb
    intro n
    obtain ⟨vy,cy,rfl⟩ := link vx cx my mj n
    exact (fe _).mpr ⟨y,vy,cy,rfl⟩
  have small : (B.expand l).length ≤ 128 := by rw [B.expand_length]; omega
  have zero := selected_zero f (B.expand_proper p) small z closed
  have eq : (B.expand l).filter f = (coeffs (l.filter g)).map (fun c => c.atAddr i) := by
    apply select
    · intro y _ h
      exact ((ge y).mp h).2.symm ▸ mi
    intro y my j mj
    rw [fe,ge]
    constructor
    · rintro ⟨x,vx,cx,h⟩
      have q : near (x.2.atAddr i) (y.2.atAddr j) := by
        rw [h]
        unfold near
        omega
      obtain ⟨vy,cy,ji⟩ := link vx cx my mj q
      exact ⟨⟨vy,cy⟩,ji⟩
    · rintro ⟨⟨vy,cy⟩,rfl⟩
      exact ⟨y,vy,cy,rfl⟩
  have pf := proper_filter (B.expand_proper p) f
  rw [eq] at pf zero
  have pg : Proper k (coeffs (l.filter g)) :=
    proper_coeffs p (fun _ h => (List.mem_filter.mp h).1)
  have nt : t ∈ l.filter g := List.mem_filter.mpr ⟨vt.1,(ge t).mpr ⟨vt,rfl⟩⟩
  exact reduced _ _ t.1 (List.filter_append_perm g l) (List.ne_nil_of_mem nt)
    (fun x m => ((ge x).mp (List.mem_filter.mp m).2).2) ((scale_iff pg pf).mp zero)

end Fixed.Four.Book
