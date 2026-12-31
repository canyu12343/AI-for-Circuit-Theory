import FgShift

namespace FanIn.Sample
noncomputable section

/-- A slot record stores both its address in the list and its integer. -/
structure Pick where
  shift : Nat
  index : Nat
  term : Nat

def raw (W D : Nat) (S : Nat → Nat → Nat) : List Pick :=
  (windows W).flatMap fun u => (List.range D).map (fun i => ⟨u,i,S u i⟩)

theorem raw_eq (W D : Nat) (S : Nat → Nat → Nat) :
    (raw W D S).map Pick.term = choices W D S := by
  simp [raw, choices, List.map_flatMap, Function.comp_def]

structure Stage (g d W a b : Nat) where
  D : Nat
  A : Nat → Nat
  coeff : Nat
  C : Int
  nonempty : 0 < D
  bound : 0 ≤ C
  unit : g.Coprime coeff
  large : g^(d+W) ≤ D*g^b
  tested : Tested g a b W D A (C * D)

structure Grid (g d W a : Nat) : Prop where
  base : 0 < g
  width : 0 < W
  space : W ≤ d
  look : d+W ≤ a

variable {g d W a b : Nat}

def Stage.options (s : Stage g d W a b) := raw W s.D (shifted g s.coeff s.A)

def Stage.slot (s : Stage g d W a b) (h : Grid g d W a) :
    Slot (g^d) (moduli g W) := by
  have hp := Int.mul_nonneg s.bound (Int.natCast_nonneg s.D)
  have hn := Int.mul_nonneg (Int.natCast_nonneg s.D) hp
  exact windowSlot h.base h.width (Int.add_nonneg hn hn)
    (s.tested.stagger h.base s.nonempty hp s.unit h.space h.look s.large)

theorem slot_terms (h : Grid g d W a) (s : Stage g d W a b) :
    s.options.map Pick.term = (s.slot h).terms := raw_eq _ _ _

theorem slot_cost (h : Grid g d W a) (s : Stage g d W a b) :
    stepCost (g^d) (moduli g W) (s.slot h).terms (s.slot h).budget =
       ((g^d:Nat):Int)*((W:Int)*s.D) + 4*s.C*((W:Int)*s.D)*((W:Int)*s.D) := by
  unfold stepCost
  simp only [Stage.slot, windowSlot, choices_length, moduli_length,
     Int.natCast_add, Int.natCast_mul]
  grind

def allRecords : List (Stage g d W a b) → List (List Pick)
  | [] => [[]]
  | s::ss => s.options.flatMap (fun x => (allRecords ss).map (x::·))

def evaluate (G : Nat) : List Pick → Nat
  | [] => 0
  | x::xs => x.term + G * evaluate G xs

theorem records_map (h : Grid g d W a) (ss : List (Stage g d W a b)) :
    (allRecords ss).map (evaluate (g^d)) = records (ss.map (fun s => s.slot h)) := by
  induction ss with
  | nil => simp [allRecords, records, evaluate]
  | cons s ss ih =>
    rw [allRecords, List.map_cons, records, prepend, ← slot_terms, ← ih]
    simp [List.map_flatMap, List.flatMap_map, evaluate, Function.comp_def]

theorem coll_map {α : Type} {q : Nat} (hq : 0 < q) (xs : List α) (code : α → Nat) :
    collisions q xs code = collisions q (xs.map code) id := by
  rw [coll_eq hq, coll_eq hq, pairs_map]
  rfl

theorem all_length (ss : List (Stage g d W a b)) :
    (allRecords ss).length = (ss.map (fun s => W*s.D)).prod := by
  induction ss with
  | nil => simp [allRecords]
  | cons s ss ih =>
    have he := tot_flat s.options (fun x => (allRecords ss).map (x::·)) (fun _ => 1)
    have hs : s.options.length = W*s.D := by
      have hh := congrArg List.length (raw_eq W s.D (shifted g s.coeff s.A))
      rw [List.length_map,choices_length] at hh
      exact hh
    rw [allRecords,List.map_cons,List.prod_cons,← ih]
    simp only [tot_const, Int.mul_one, List.length_map, hs] at he
    exact_mod_cast he

end
end FanIn.Sample
