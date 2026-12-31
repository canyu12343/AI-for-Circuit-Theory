import FgCancel

namespace FanIn.Sample
noncomputable section

theorem residue_lifts {p r : Nat} (hp : 0 < p) (hr : 0 < r) (x y : Nat) :
    tot (List.range r) (fun j => eqmod (p*r) (x+p*j) y) = eqmod p x y := by
  have h (j : Nat) : eqmod (p*r) (x+p*j) y =
      eqmod p x y * eqmod r (x/p+j) (y/p) := by
    simpa using eqmod_step hp r x y j 0
  simp only [h, tot_lmul]
  have hx : tot (List.range r) (fun j => eqmod r (x/p+j) (y/p)) = 1 := by
    have he := cyclic' r (x/p) (fun u => flag (y/p%r = u))
    rw [hit_sum, flag_true (Nat.mod_lt _ hr)] at he
    simpa only [eqmod, eq_comm] using he
  rw [hx, Int.mul_one]

variable {α : Type}
def tally (xs : List α) (include' : α → Prop) (l r : α → Nat)
    (p x y : Nat) : Int :=
  tot xs fun u => flag (include' u) * eqmod p (x+l u) (y+r u)

def regular (xs : List α) (include' : α → Prop) (l r : α → Nat)
    (p : Nat) (B : Int) : Prop :=
  ∀ x y, (p:Int) * tally xs include' l r p x y ≤ B

theorem tally_lifts (xs : List α) (I : α → Prop) (l r : α → Nat)
    {p s : Nat} (hp : 0 < p) (hs : 0 < s) (x y : Nat) :
    tot (List.range s) (fun j => tally xs I l r (p*s) (x+p*j) y) =
      tally xs I l r p x y := by
  unfold tally
  rw [swap]
  apply tot_congr
  intro u _
  simp only [tot_lmul,Nat.add_right_comm x _ (l u), residue_lifts hp hs]

theorem regular.lower {xs : List α} {I : α → Prop} {l r : α → Nat}
    {p q : Nat} {B : Int} (h : regular xs I l r q B)
    (hq : 0<q) (hd : p ∣ q) : regular xs I l r p B := by
  obtain ⟨s,rfl⟩ := hd
  have hp := Nat.pos_of_mul_pos_right hq
  have hs := Nat.pos_of_mul_pos_left hq
  intro x y
  have hh := tot_bound (xs := List.range s) (f := fun j =>
    ((p*s : Nat):Int) * tally xs I l r (p*s) (x+p*j) y) (fun _ _ => h _ _)
  rw [tot_lmul, tally_lifts xs I l r hp hs, List.length_range, Int.natCast_mul] at hh
  apply Int.le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hs)
  rw [← Int.mul_assoc,Int.mul_comm (s:Int) (p:Int)]
  exact hh

theorem regular.scale {xs : List α} {I : α → Prop} {l r : α → Nat}
    {p c : Nat} {B : Int} (h : regular xs I l r p B)
    (hp : 0<p) (hc : p.Coprime c) :
    regular xs I (fun u => c*l u) (fun u => c*r u) p B := by
  intro x y
  obtain ⟨a,b,hu⟩ := unit_shift hp hc x y
  apply Int.le_trans _ (h a b)
  apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg p)
  apply tot_mono
  intro u _
  exact Int.mul_le_mul_of_nonneg_left (hu _ _) (flag_nonneg _)

theorem regular.higher {xs : List α} {I : α → Prop} {l r : α → Nat}
    {p q D : Nat} {B : Int} (h : regular xs I l r p B)
    (hp : 0<p) (hd : p ∣ q) (hu : q ≤ D*p) :
    regular xs I l r q ((D:Int)*B) := by
  intro x y
  have hh : tally xs I l r q x y ≤ tally xs I l r p x y := by
    apply tot_mono
    intro u _
    exact Int.mul_le_mul_of_nonneg_left (eqmod_mono hd _ _) (flag_nonneg _)
  have h0 : 0 ≤ tally xs I l r q x y :=
    tot_nonneg fun u _ => Int.mul_nonneg (flag_nonneg _) (eqmod_nonneg _ _ _)
  have hc : (q:Int) ≤ (D:Int)*p := by exact_mod_cast hu
  have h1 := Int.mul_le_mul hc hh h0
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (Int.natCast_pos.mpr hp)))
  rw [Int.mul_assoc] at h1
  exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left (h _ _) (Int.natCast_nonneg _))

def indexPairs (D : Nat) := (List.range D).flatMap fun i => (List.range D).map (Prod.mk i)

def unequal (ij : Nat × Nat) : Prop := ij.1 ≠ ij.2

structure Tested (g a b W D : Nat) (A : Nat → Nat) (B : Int) : Prop where
  margin : regular (List.range D) (fun _ => True) A (fun _ => 0) (g^b) B
  diff : ∀ v<W, regular (indexPairs D) unequal (fun ij => A ij.1)
    (fun ij => g^v * A ij.2) (g^a) ((D:Int)*B)

variable {g a b W D : Nat} {A : Nat → Nat} {B : Int}
theorem Tested.margin_at (h : Tested g a b W D A B) (hg : 0 < g) (hD : 0 < D)
    (hB : 0 ≤ B) {s : Nat} (hds : g^s ≤ D*g^b) :
    regular (List.range D) (fun _ => True) A (fun _ => 0) (g^s) ((D:Int)*B) := by
  rcases Nat.le_total s b with hs | hs
  · intro x y
    apply Int.le_trans ((h.margin.lower (Nat.pow_pos hg) (Nat.pow_dvd_pow g hs)) x y)
    have hp := Int.mul_le_mul_of_nonneg_right
      (show (1:Int) ≤ D by omega) hB
    rw [Int.one_mul] at hp
    exact hp
  · exact h.margin.higher (Nat.pow_pos hg) (Nat.pow_dvd_pow g hs) hds

end
end FanIn.Sample
