import FaBarrier

namespace Fixed

/-- Integer addresses with separated, uniquely represented nonzero differences.
    The carrier can be larger than the list of addresses used in an identity. -/
structure Addresses where
  has : Int → Prop
  step : ∀ i, has i → (32768:Int) ∣ i
  unique : ∀ a b c d, has a → has b → has c → has d →
    a ≠ b → a-b=c-d → a=c

namespace Addresses
variable (S : Addresses)
variable {i j p q : Int} {a b : Term}

def accepts (S : Addresses) (l : List Int) : Prop := ∀ i ∈ l, S.has i

theorem clear (si : S.has i) (sj : S.has j)
    (h : i ≤ j+1792) (g : j ≤ i+1792) : i=j := by
  have d := Int.dvd_sub (S.step _ si) (S.step _ sj)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  omega

theorem single_unique (si : S.has i) (sj : S.has j)
    (n : near (a.atAddr i) b) (m : near (a.atAddr j) b) : i=j := by
  simp only [near,Term.atAddr] at n m
  exact S.clear si sj (by omega) (by omega)

theorem pair_unique (si : S.has i) (sj : S.has j) (sp : S.has p) (sq : S.has q)
    (ne : i≠p)
    (n : near (a.atAddr i) (b.atAddr p)) (m : near (a.atAddr j) (b.atAddr q)) :
    i=j := by
  have d := Int.dvd_sub
    (Int.dvd_sub (S.step _ si) (S.step _ sp))
    (Int.dvd_sub (S.step _ sj) (S.step _ sq))
  simp only [near,Term.atAddr] at n m
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
  exact S.unique _ _ _ _ si sp sj sq ne (by omega)
end Addresses

/-- Each predicate can block at most one address. -/
theorem spare {l : List Int} (clean : l.Nodup) (bs : List (Int → Prop))
    (small : bs.length < l.length)
    (one : ∀ f ∈ bs, ∀ i ∈ l, ∀ j ∈ l, f i → f j → i=j) :
    ∃ i ∈ l, ∀ f ∈ bs, ¬ f i := by
  induction bs generalizing l with
  | nil =>
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil l (by intro e; simp [e] at small)
    exact ⟨i,m,by simp⟩
  | cons b bs ih =>
    rw [List.length_cons] at small
    by_cases hit : ∃ i ∈ l, b i
    · obtain ⟨i,m,bi⟩ := hit
      have sub : l.erase i ⊆ l := List.erase_subset
      obtain ⟨j,n,u⟩ := ih (clean.erase i) (by rw [List.length_erase_of_mem m]; omega)
        (fun f mf x mx y my => one f (List.mem_cons_of_mem _ mf) x (sub mx) y (sub my))
      refine ⟨j,sub n,?_⟩
      intro f mf
      rcases List.mem_cons.mp mf with rfl | h
      · exact fun bj => (clean.mem_erase_iff.mp n).1
          (one f (by simp) j (sub n) i m bj bi)
      exact u f h
    obtain ⟨i,m,u⟩ := ih clean (by omega)
      (fun f mf => one f (List.mem_cons_of_mem _ mf))
    refine ⟨i,m,?_⟩
    intro f mf
    rcases List.mem_cons.mp mf with rfl | h
    · exact fun bi => hit ⟨i,m,bi⟩
    exact u f h

namespace Addresses
variable (S : Addresses)

def conflict (a : Term) (w : Word) (i : Int) : Prop :=
  ∃ j ∈ w.addr, i≠j ∧ near (a.atAddr i) (w.coef.atAddr j)

theorem free_address {p : List Int} {ws : List Word} {r : List Term}
    (a : Term) (clean : p.Nodup) (inside : S.accepts p)
    (valid : ∀ w ∈ ws, S.accepts w.addr)
    (small : ws.length + r.length < p.length) :
    ∃ i ∈ p,
      (∀ w ∈ ws, ∀ j ∈ w.addr, near (a.atAddr i) (w.coef.atAddr j) → i=j) ∧
      ∀ y ∈ r, ¬near (a.atAddr i) y := by
  let lone := fun y : Term => fun i : Int => near (a.atAddr i) y
  let masks := ws.map (conflict a) ++ r.map lone
  have one : ∀ f ∈ masks, ∀ i ∈ p, ∀ j ∈ p, f i → f j → i=j := by
    intro f mf i mi j mj
    rcases List.mem_append.mp mf with h|h
    · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp h
      rintro ⟨u,mu,ne,n⟩ ⟨v,mv,_,m⟩
      exact S.pair_unique (inside i mi) (inside j mj)
        (valid w mw u mu) (valid w mw v mv) ne n m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
    exact S.single_unique (inside i mi) (inside j mj)
  obtain ⟨i,mi,free⟩ := spare clean masks (by simpa [masks] using small) one
  refine ⟨i,mi,?_,?_⟩
  · intro w mw j mj n
    by_cases e : i=j
    · exact e
    exact (free (conflict a w)
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨w,mw,rfl⟩))) ⟨j,mj,e,n⟩).elim
  intro y my
  exact free (lone y) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y,my,rfl⟩)))

#print axioms free_address
end Addresses
end Fixed
