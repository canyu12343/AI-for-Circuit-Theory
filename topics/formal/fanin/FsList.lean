import FsResidue

namespace FanIn.Star

/-- Requests and stored representatives are listed chronologically.
The underlying chain is listed in reverse chronological order. -/
def entries (g : Nat) : Nat → List Request → List Nat
  | _, [] => []
  | x, r::rs => store g x r :: entries g (store g x r) rs

def lastValue (g : Nat) : Nat → List Request → Nat
  | x, [] => x
  | x, r::rs => lastValue g (store g x r) rs

def cost (g : Nat) (rs : List Request) :=
  (rs.map fun r => 2*width g r.modulus).sum

def Valid (rs : List Request) : Prop := ∀ r∈rs, 0<r.modulus

variable {g x : Nat} {xs : List Nat} {rs : List Request}

theorem entries_append (g x : Nat) (rs more : List Request) :
    entries g x (rs++more)=entries g x rs++entries g (lastValue g x rs) more := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,entries,entries,List.cons_append,lastValue,ih]

theorem last_append (g x : Nat) (rs more : List Request) :
    lastValue g x (rs++more)=lastValue g (lastValue g x rs) more := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih => rw [List.cons_append,lastValue,lastValue,ih]

theorem entries_spec (hg : 2≤g) (pos : 0<x) (good : Valid rs) :
    (entries g x rs).length=rs.length ∧
    (x::entries g x rs).Pairwise (fun a b => a<b) ∧
    ∀ rv∈rs.zip (entries g x rs),
      0<rv.2 ∧ rv.2%rv.1.modulus=rv.1.residue%rv.1.modulus := by
  induction rs generalizing x with
  | nil => simp [entries]
  | cons r rs ih =>
    have large := store_larger hg pos r
    have v : 0<store g x r := by omega
    obtain ⟨len,inc,mods⟩ := ih v (fun _ h => good _ (List.mem_cons_of_mem _ h))
    rw [entries,List.length_cons,List.length_cons,List.zip_cons_cons]
    refine ⟨by omega,List.pairwise_cons.mpr ⟨?_,inc⟩,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with e|old
      · omega
      have := (List.pairwise_cons.mp inc).1 _ old
      omega
    · intro pair h
      rcases List.mem_cons.mp h with e|old
      · subst pair
        exact ⟨v,store_mod g x (good r (List.mem_cons_self ..))⟩
      · exact mods _ old

/-- Store an arbitrary finite list on a single existing star chain.
All representatives, in their specified order, occur in the extension. -/
theorem Path.prescribe (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (good : Valid rs) :
    ∃ ys, Made g xs ys (lastValue g x rs) (cost g rs) ∧
      List.Sublist ((entries g x rs).reverse++xs) ys := by
  induction rs generalizing xs x with
  | nil => exact ⟨xs,.same p atX _,by simp [entries]⟩
  | cons r rs ih =>
    obtain ⟨mid,h⟩ := p.store_one hg atX (good r (List.mem_cons_self ..))
    have mark := h.mark (by rw [atX]; exact store_larger hg (atX ▸ p.pos) r)
    obtain ⟨out,f,list⟩ := ih h.path h.endpt (fun _ hm => good _ (List.mem_cons_of_mem _ hm))
    refine ⟨out,h.thenDo f,?_⟩
    rw [entries,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (mark.append_left _).trans list

theorem prescribe (hg : 2≤g) (good : Valid rs) :
    ∃ xs, Path g xs ∧ xs.headD 1=lastValue g 1 rs ∧ xs.length≤cost g rs ∧
      List.Sublist (entries g 1 rs).reverse xs ∧ xs.headD 1≤g^cost g rs := by
  obtain ⟨xs,h,list⟩ := Path.unit.prescribe hg rfl good
  have size : xs.length≤cost g rs := by simpa using h.cost
  exact ⟨xs,h.path,h.endpt,size,by simpa using list,
    Nat.le_trans h.path.max (Nat.pow_le_pow_right (by omega : 0<g) size)⟩

end FanIn.Star
