import SdHigh

/-! Enumerating digit multisets gives an explicit covering list.
Repeated residues are allowed and only increase this upper bound. -/

namespace Shift.Depth

/-- Sums using at most n occurrences of labels 1 through a.
Branch on whether at least one copy of the largest label was used. -/
def sums : Nat → Nat → List Int
  | 0, _ => [0]
  | _+1, 0 => [0]
  | a+1, n+1 => sums a (n+1) ++ (sums (a+1) n).map (fun x => x + digit (a+1))
termination_by a n => a+n

theorem sums_length (a n : Nat) : (sums a n).length = bin (a+n) n := by
  cases a with
  | zero => simp [sums]
  | succ a =>
    cases n with
    | zero => simp [sums]
    | succ n =>
      rw [sums,List.length_append,List.length_map,sums_length a (n+1),
        sums_length (a+1) n, show a+1+n=a+(n+1) by omega,
        show a+1+(n+1)=(a+(n+1))+1 by omega,bin]
      omega
termination_by a+n

theorem sums_cover (a n : Nat) (l : List Nat)
    (ok : ∀ i ∈ l, 0 < i ∧ i ≤ a) (len : l.length ≤ n) : val l ∈ sums a n := by
  cases a with
  | zero =>
    have el : l = [] := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l ne
      have := ok i hi
      omega
    simp [el,sums]
  | succ a =>
    cases n with
    | zero =>
      have el : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [el,sums]
    | succ n =>
      rw [sums,List.mem_append]
      by_cases h : a+1 ∈ l
      · obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp h
        have hi : ∀ i ∈ s++t, 0<i ∧ i≤a+1 := by
          intro i mem
          apply ok i
          rcases List.mem_append.mp mem with left|right
          · simp [left]
          simp [right]
        have sz : (s++t).length ≤ n := by simp at len ⊢;omega
        have sub := sums_cover (a+1) n (s++t) hi sz
        refine .inr (List.mem_map.mpr ⟨val (s++t),sub,?_⟩)
        simp only [val,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        omega
      refine .inl (sums_cover a (n+1) l ?_ len)
      intro i hi
      have le := ok i hi
      have ne : i ≠ a+1 := fun e => h (e ▸ hi)
      omega
termination_by a+n

theorem signed_units (h : Nat) (pos : 0 < h) (z : Int) :
    ∃ l, valid h l ∧ l.length = z.natAbs ∧ val l = z := by
  have unit : ∀ s n, ∃ l, valid h l ∧ l.length = n ∧ val l = signed s (n:Int) := by
    intro s n
    induction n with
    | zero => exact ⟨[],by simp [valid],rfl,by simp [signed]⟩
    | succ n ih =>
      obtain ⟨l,ok,len,e⟩ := ih
      refine ⟨[code s 0]++l,?_,by simp [len],?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with mem|mem
        · exact valid_code s pos i mem
        exact ok i mem
      rw [val_append,val_code,e,Int.pow_zero]
      cases s <;> simp [signed] <;> omega
  by_cases q : 0 ≤ z
  · obtain ⟨l,ok,len,e⟩ := unit false z.natAbs
    exact ⟨l,ok,len,by simp [signed] at e;omega⟩
  obtain ⟨l,ok,len,e⟩ := unit true z.natAbs
  exact ⟨l,ok,len,by simp [signed] at e;omega⟩

/-- Candidate h-bit residues when there are at most n marked paths.
One extra occurrence is available for rounding the omitted low turns. -/
def residues (h n : Nat) : List Int :=
  (sums (2*h) (n+1)).map (fun z => z % 2^h)

theorem residues_length (h n : Nat) :
    (residues h n).length = bin (2*h + (n+1)) (n+1) := by
  rw [residues,List.length_map,sums_length]

variable {S d j H h n : Nat} {x : Int}

theorem Circuit.cover (c : Circuit S d x) (cut : Cut S d j H) (hp : 0 < h)
    (allowed : tail d j ≤ n) : (x/2^H) % 2^h ∈ residues h n := by
  obtain ⟨l,m,err,ok,_,bound,e⟩ := c.high cut h
  obtain ⟨k,kok,ks,ke⟩ := signed_units h hp err
  have lk : valid h (l++k) := by
    intro i hi
    rcases List.mem_append.mp hi with mem|mem
    · exact ok i mem
    exact kok i mem
  have len : (l++k).length ≤ n+1 := by rw [List.length_append,ks];omega
  have hs := sums_cover (2*h) (n+1) _ lk len
  refine List.mem_map.mpr ⟨_,hs,?_⟩
  rw [val_append,ke,e,Int.add_mul_emod_self_right]

end Shift.Depth
