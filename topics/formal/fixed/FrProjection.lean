import FrGraph

/-!
Integer projection for three three-address letters.
A six-word identity with all three letters cannot mix their coefficients.
For up to four words the assumption on the presence of all letters is unnecessary.
-/
namespace Fixed.Four.Book

private theorem noThree {V : Type} (G : Contacts V) (x : V) (small : AtMost V 3)
    (cov : G.Covered) : False := by
  obtain ⟨a,b,c,xa,xb,xc,ab,ac,bc,_⟩ := cov x
  have ax := G.ne xa
  have bx := G.ne xb
  have cx := G.ne xc
  have impossible := small [x,a,b,c] (by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or]
    grind)
  simp at impossible

private theorem drop {l : List Token} (diff : ¬ Uniform l) {n : Nat}
    (len : l.length ≤ n+1) : AtMost (Vertex l) n := by
  apply Classical.byContradiction
  intro notSmall
  apply diff
  intro v t vt
  by_cases eq : rep v = t
  · rw [signature,eq]
  exact False.elim (notSmall (vertex_drop (rep_own v) vt eq len))

private theorem empty_of_reduced (B : Book) {l : List Token} {k : Int}
    (len : l.length ≤ 6) (case : Rainbow l ∨ l.length ≤ 4)
    (reduced : Reduced k l) (p : Proper k (coeffs l)) (z : score k (B.expand l) = 0) :
    l = [] := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil l ne
  have full : B.Full l := fun {_ _ _} => coverage len reduced p z
  have cov := graph_covered len full
  by_cases same : Uniform l
  · have opp := graph_opposite len full same p z
    rcases case with rgb | small
    · exact Contacts.noSix _ (vertex_bound len) opp (three_colors len full rgb)
    · exact Contacts.noShort _ (vtx m) (vertex_bound (by omega)) opp
  rcases case with rgb | small
  · exact Contacts.noFive _ (drop same len) cov (three_colors len full rgb)
  · exact noThree _ (vtx m) (drop same small) cov

/-- Projection through a legal three-letter book. Offsets are arbitrary integers,
including negative ones, and occurrences are counted with multiplicity. -/
theorem project (B : Book) {l : List Token} {k : Int}
    (len : l.length ≤ 6) (case : Rainbow l ∨ l.length ≤ 4)
    (proper : Proper k (coeffs l)) (zero : score k (B.expand l) = 0) :
    ∀ c, score k (coeffs (single c l)) = 0 := by
  obtain ⟨r,sub,red,z,step,keep⟩ := B.reduce proper zero
  have lr : r.length ≤ 6 := by rcases step with rfl | small <;> omega
  have good : Rainbow r ∨ r.length ≤ 4 := by
    rcases step with rfl | small
    · exact case
    · exact .inr (by omega)
  have empty := B.empty_of_reduced lr good red (proper_coeffs proper sub) z
  intro c
  rw [← keep c, empty]
  rfl

theorem six (B : Book) {l : List Token} {k : Int}
    (len : l.length = 6) (all : Rainbow l)
    (proper : Proper k (coeffs l)) (zero : score k (B.expand l) = 0) :
    ∀ c, score k (coeffs (single c l)) = 0 :=
  B.project (Nat.le_of_eq len) (.inl all) proper zero

end Fixed.Four.Book

#print axioms Fixed.Four.Book.project
#print axioms Fixed.Four.Book.six
