import FgWindows
namespace FanIn.Sample
noncomputable section

def choices (W D : Nat) (S : Nat → Nat → Nat) : List Nat :=
  (windows W).flatMap fun u => (List.range D).map (S u)

theorem choices_length (W D : Nat) (S : Nat → Nat → Nat) :
    (choices W D S).length = W*D := by
  have h := tot_flat (windows W) (fun u => (List.range D).map (S u)) (fun _ => 1)
  have hl : ((choices W D S).length : Int) = (W : Int)*D := by
    simpa only [choices, tot_const, Int.mul_one, List.length_map, windows,
      List.length_range] using h
  exact_mod_cast hl

theorem diag_size (D : Nat) (t : Int) :
    pairs (List.range D) (fun i j => flag (i=j)*t) = (D : Int) * t := by
  unfold pairs
  simp only [tot_rmul, hit_sum]
  have hc := tot_congr (xs := List.range D) (f := fun i => flag (i<D))
    (g := fun _ => (1:Int)) (fun _ hi => flag_true (List.mem_range.mp hi))
  rw [hc, tot_const, List.length_range, Int.mul_one]

theorem eqmod_cancel {q x y : Nat} (hq : 0 < q) (v : Nat) :
    eqmod q (x+v) (y+v) = eqmod q x y := by
  have h : (x+v)%q = (y+v)%q ↔ x%q = y%q := by
    constructor
    · intro he
      have hlt := Nat.mod_lt v hq
      let w := q - v%q
      have hw : v%q+w=q := by unfold w; omega
      have h1 := congrArg (fun t => (t+w)%q) he
      simp only [Nat.mod_add_mod, Nat.add_assoc] at h1
      have aux (a : Nat) : (a+(v+w))%q = a%q := by
        rw [← Nat.add_mod_mod a (v+w) q, ← Nat.mod_add_mod v q w, hw,
          Nat.mod_self, Nat.add_zero]
      rw [aux, aux] at h1
      exact h1
    · intro he
      rw [← Nat.mod_add_mod x q v, ← Nat.mod_add_mod y q v, he]
  unfold eqmod
  rw [h]

def off (D : Nat) (S : Nat → Nat → Nat) (q x y u v : Nat) : Int :=
  pairs (List.range D) fun i j => flag (¬(u=v ∧ i=j)) * eqmod q (x+S u i) (y+S v j)

theorem diag_fixed {q : Nat} (hq : 0<q) (D : Nat) (S : Nat → Nat → Nat) (x y u v : Nat) :
    pairs (List.range D) (fun i j => eqmod q (x+S u i) (y+S v j)) =
     flag (u=v) * ((D:Int) * eqmod q x y) + off D S q x y u v := by
  have h (i j : Nat) : eqmod q (x+S u i) (y+S v j) =
      flag (u=v) * (flag (i=j)*eqmod q x y) +
      flag (¬(u=v ∧ i=j)) * eqmod q (x+S u i) (y+S v j) := by
    by_cases hu : u=v
    · subst v
      by_cases hi : i=j
      · subst j; simp [eqmod_cancel hq]
      · simp [hi]
    · simp [hu]
  unfold off
  rw [← diag_size D (eqmod q x y), ← pairs_lmul, ← pairs_add]
  exact pairs_congr fun i _ j _ => h i j

theorem split_choices {q : Nat} (hq : 0<q) (W D : Nat) (S : Nat → Nat → Nat) (x y : Nat) :
    matchesAt (choices W D S) q x y =
      ((W*D : Nat) : Int) * eqmod q x y + pairs (windows W) (off D S q x y) := by
  have h : matchesAt (choices W D S) q x y =
      pairs (windows W) (fun u v => pairs (List.range D)
        (fun i j => eqmod q (x+S u i) (y+S v j))) := by
    unfold matchesAt choices
    rw [pairs_flat]
    simp only [tot_map, pairs]
  rw [h]
  simp only [diag_fixed hq, pairs_add, windows, diag_size, Int.natCast_mul, Int.mul_assoc]

end
end FanIn.Sample
