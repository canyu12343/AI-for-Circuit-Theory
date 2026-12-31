import FaPivot
import FrProjection

namespace Fixed

theorem word_proper {k : Int} {x : Term} {w : List Int}
    (p : 0 ≤ x.exp+k) (a : ∀ i ∈ w, 0 ≤ i) :
    Proper k (Word.mk x w).terms := by
  intro t m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  have h := a i mi
  simp only [Term.atAddr]
  omega

namespace Four.Book

/-- The D address block is separated from all nine addresses in the book. -/
structure WithD (B : Book) (S : Addresses) (d : List Int) : Prop where
  len : d.length = 8
  clean : d.Nodup
  positive : ∀ i ∈ d, 0 ≤ i
  inside : S.accepts d
  base : ∀ c, S.accepts (B.words c)
  disjoint : ∀ c, ∀ i ∈ d, i ∉ B.words c

theorem expand_words (B : Book) (l : List Token) :
    (l.map B.word).flatMap Word.terms = B.expand l := by
  rw [List.flatMap_map]
  rfl

/-- Test equations as integer identities. The two D occurrences cancel,
    and all three other coordinates are individually zero. -/
theorem sixD (B : Book) {S : Addresses} {d : List Int}
    (book : B.WithD S d) {a b : Term} {l : List Token} {k : Int}
    (len : l.length = 6) (all : Rainbow l)
    (proper : Proper k (coeffs l)) (pa : 0 ≤ a.exp+k) (pb : 0 ≤ b.exp+k)
    (zero : score k (twoWords d a b (B.expand l)) = 0) :
    a.exp=b.exp ∧ a.pos≠b.pos ∧ ∀ c, score k (coeffs (single c l)) = 0 := by
  have va : ∀ w ∈ l.map B.word, S.accepts w.addr := by
    intro w m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact book.base t.1
  have di : ∀ w ∈ l.map B.word, ∀ i ∈ d, i ∉ w.addr := by
    intro w m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact book.disjoint t.1
  have tiny : ∀ w ∈ l.map B.word, w.addr.length ≤ 3 := by
    intro w m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact Nat.le_of_eq (B.len t.1)
  have fit : Proper k (twoWords d a b (B.expand l)) := by
    exact proper_append.mpr ⟨word_proper pa book.positive,
      proper_append.mpr ⟨word_proper pb book.positive,B.expand_proper proper⟩⟩
  have h := cancelD (a:=a) (b:=b) (k:=k)
    S book.len book.clean book.inside va di (by simp [len]) tiny
    (by rw [expand_words]; exact fit) (by rw [expand_words]; exact zero)
  rw [expand_words] at h
  exact ⟨h.1,h.2.1,B.six len all proper h.2.2⟩

#print axioms sixD
end Four.Book
end Fixed
