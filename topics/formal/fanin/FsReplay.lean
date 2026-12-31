import FsStar

/-! Small explicit star programs. A row gives only the additional
summands. The current endpoint is a mandatory input to every row. -/
namespace FanIn.Star

def interpret (g : Nat) : List Nat → List (List Nat) → Option (List Nat)
  | xs, [] => some xs
  | xs, row::rs =>
    if 1≤row.length ∧ row.length<g ∧ row.all (fun v => decide (v∈1::xs))=true then
      interpret g ((xs.headD 1+row.sum)::xs) rs
    else none

theorem sound {g : Nat} {xs ys : List Nat} {rs : List (List Nat)}
    (p : Path g xs) (ok : interpret g xs rs=some ys) :
    Path g ys ∧ List.IsSuffix xs ys ∧ ys.length=xs.length+rs.length := by
  induction rs generalizing xs with
  | nil =>
    rw [interpret] at ok
    cases ok
    exact ⟨p,⟨[],rfl⟩,rfl⟩
  | cons row rs ih =>
    rw [interpret] at ok
    split at ok
    · rename_i tests
      obtain ⟨a,b,c⟩ := tests
      have old : ∀ v∈row, v∈1::xs := by simpa using c
      obtain ⟨path,tail,len⟩ := ih (p.step row a b old) ok
      rw [List.length_cons] at len ⊢
      exact ⟨path,(List.suffix_cons ..).trans tail,by omega⟩
    · contradiction

end FanIn.Star
