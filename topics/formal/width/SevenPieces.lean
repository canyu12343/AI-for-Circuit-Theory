import SevenCert
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {m : Marks} {book n : Nat}
def Ready (m : Marks) (book : Nat) := ∃ p, testPlan m (legal book m) p
def Parts (m : Marks) (book : Nat) (rows : List Pair) :=
  ∃ ps, zipped (testFive m (legal book m)) rows ps

theorem zipped_exists {α β : Type} {test : α → β → Bool} {xs : List α}
    (all : ∀ x∈xs, ∃ y, test x y) : ∃ ys, zipped test xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := all x List.mem_cons_self
    obtain ⟨ys,hys⟩ := ih (fun a ha => all a (List.mem_cons_of_mem _ ha))
    exact ⟨y::ys,by simp only [zipped,hy,hys,Bool.true_and]⟩

theorem part (m : Marks) (book : Nat) (rows : List Pair) (plans : List FiveProof)
    (ok : zipped (testFive m (legal book m)) rows plans) : Parts m book rows :=
  ⟨plans,ok⟩

theorem combine (m : Marks) (book : Nat) (rows : List Pair) (n : Nat)
    (l : Parts m book (rows.take n)) (r : Parts m book (rows.drop n)) :
    Parts m book rows := by
  obtain ⟨_,hl⟩ := l
  obtain ⟨_,hr⟩ := r
  apply zipped_exists
  intro g hg
  have both : g∈rows.take n ++ rows.drop n := by rw [List.take_append_drop];exact hg
  exact (List.mem_append.mp both).elim (zipped_ok hl g) (zipped_ok hr g)

theorem assemble (m : Marks) (book : Nat) (p q : Tree)
    (ok : testTree m (legal book m) m.first [(0,m.d)] p &&
      testTree m (legal book m) m.second [(0,m.C)] q)
    (rest : Parts m book m.rows) : Ready m book := by
  obtain ⟨ps,hps⟩ := rest
  exact ⟨.byLayout p q ps,by rw [testPlan,ok,hps];rfl⟩

theorem useReady (gs : List Mesh.Grid) (m : Marks) (book : Nat)
    (fit : gs.all (agrees book m)) (proof : Ready m book) : Working gs := by
  obtain ⟨p,hp⟩ := proof
  intro g hg
  exact ⟨⟨book,m,p⟩,by simp only [verify,List.all_eq_true.mp fit g hg,hp,Bool.true_and]⟩

def Batch (grids : Nat → List Mesh.Grid) (lo hi : Nat) :=
  ∀ idx, lo≤idx → idx<hi → Working (grids idx)

theorem entry (grids : Nat → List Mesh.Grid) (i : Nat) (ok : Working (grids i)) :
    Batch grids i (i+1) := by
  intro idx l h
  rw [show idx=i by omega];exact ok

theorem append {grids : Nat → List Mesh.Grid} {lo mid hi : Nat}
    (a : Batch grids lo mid) (b : Batch grids mid hi) : Batch grids lo hi := by
  intro idx l h
  rcases Nat.lt_or_ge idx mid with k|k
  · exact a _ l k
  exact b _ k h

theorem checked {grids : Nat → List Mesh.Grid} {count : Nat} (all : Batch grids 0 count) :
    Accepted count grids := fun i h => all i (Nat.zero_le _) h

#print axioms assemble
#print axioms useReady
#print axioms checked
end Safe.Seven.Check
