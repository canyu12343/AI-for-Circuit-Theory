import Std

/-!
An entry describes the lowest copy of a whole nonzero b-bit digit.
A zero tag records an unpaired digit. A positive tag records the distance
in radix digits to the higher copy. The physical compiler needs only
distinct lower-copy positions, in addition to the value identity.
-/
namespace Shift.Positive

structure Entry where
  pos : Nat
  digit : Nat
  tag : Nat
deriving Repr, DecidableEq

def Entry.low (b : Nat) (e : Entry) : Nat := 2^(b*e.pos) * e.digit

def repeatAt (b t z : Nat) : Nat := if t = 0 then z else z + 2^(b*t)*z

def Entry.value (b : Nat) (e : Entry) : Nat := repeatAt b e.tag (Entry.low b e)

def total (f : Entry → Nat) (l : List Entry) : Nat := (l.map f).sum

@[simp] theorem total_nil (f : Entry → Nat) : total f [] = 0 := rfl

@[simp] theorem total_cons (f : Entry → Nat) (e : Entry) (l : List Entry) :
    total f (e :: l) = f e + total f l := by simp [total]

@[simp] theorem total_append (f : Entry → Nat) (l r : List Entry) :
    total f (l ++ r) = total f l + total f r := by simp [total]

theorem total_perm {l r : List Entry} (f : Entry → Nat) (p : l.Perm r) :
    total f l = total f r := by
  induction p with
  | nil => rfl
  | cons e _ ih => simp only [total_cons, ih]
  | swap x y l => simp only [total_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem total_tag {l : List Entry} {t : Nat} (b : Nat) (h : ∀ e ∈ l, e.tag = t) :
    total (Entry.value b) l = repeatAt b t (total (Entry.low b) l) := by
  induction l with
  | nil => simp [repeatAt]
  | cons e l ih =>
    have p := h e (List.mem_cons_self ..)
    rw [total_cons, total_cons, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    unfold Entry.value repeatAt
    rw [p]
    split <;> simp only [Nat.mul_add] <;> omega

def Digits (b : Nat) (l : List Entry) : Prop :=
  ∀ e ∈ l, 0 < e.digit ∧ e.digit < 2^b

def keys (L : Nat) : List Entry → List (Nat × Nat)
  | [] => []
  | e :: l =>
    if e.tag = 0 then (e.pos/L,e.digit) :: keys L l else keys L l

@[simp] theorem keys_append (L : Nat) (l r : List Entry) :
    keys L (l ++ r) = keys L l ++ keys L r := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases ht : e.tag = 0 <;> simp [keys, ht, ih]

theorem keys_mem {L : Nat} {a : Nat × Nat} {l : List Entry} :
    a ∈ keys L l ↔ ∃ e ∈ l, e.tag = 0 ∧ (e.pos/L, e.digit) = a := by
  induction l with
  | nil => simp [keys]
  | cons e l ih =>
    rw [keys]
    by_cases ht : e.tag = 0
    · simp [ht, ih, or_and_right, exists_or, eq_comm]
    · simp [ht, ih, or_and_right, exists_or]

/-- The four packing invariants and the exact count of paid digits. -/
structure Packed (b L start n : Nat) (l : List Entry) : Prop where
  digits : Digits b l
  loc : ∀ e ∈ l, start ≤ e.pos ∧ e.pos < start + n ∧ e.tag < L
  distinct : (l.map Entry.pos).Nodup
  fresh : (keys L l).Nodup
  count : 2*l.length ≤ n + (keys L l).length

theorem Packed.skip {b L i n : Nat} {l : List Entry}
    (h : Packed b L (i+1) n l) : Packed b L i (n+1) l := by
  refine ⟨h.digits, ?_, h.distinct, h.fresh, Nat.le_trans h.count (by omega)⟩
  intro e he
  have := h.loc e he
  omega

theorem Packed.leftovers {b L n : Nat} {l : List Entry}
    (h : Packed b L 0 n l) (hL : 0 < L)
    (C : Nat) (hC : n ≤ C*L) :
    (keys L l).length ≤ (2^b-1)*C := by
  let zone := (List.range C).flatMap (fun i => (List.range (2^b-1)).map (fun k => (i,k+1)))
  have sub : keys L l ⊆ zone := by
    intro z hz
    obtain ⟨e, he, _, eq⟩ := keys_mem.mp hz
    have hd := h.digits e he
    have hi := h.loc e he
    have hj : e.pos / L < C := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
    rw [← eq]
    exact List.mem_flatMap.mpr ⟨e.pos/L, List.mem_range.mpr hj,
      List.mem_map.mpr ⟨e.digit-1, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩
  have len : zone.length = (2^b-1)*C := by
    simp only [zone, List.length_flatMap, List.length_map, List.length_range,
      List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  exact len ▸ h.fresh.length_le_of_subset sub

end Shift.Positive
