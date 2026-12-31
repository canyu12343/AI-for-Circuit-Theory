import FsDigit

/-! Arbitrary positive moduli and arbitrary requested residues, with
values completed by star steps on a single preliminary chain. -/
namespace FanIn.Star

structure Request where
  modulus : Nat
  residue : Nat

def adjustment (g x : Nat) (r : Request) : Nat :=
  let N := r.modulus
  (r.residue%N+N-(g^width g N*x)%N)%N

def store (g x : Nat) (r : Request) : Nat :=
  g^width g r.modulus*x+adjustment g x r

variable {g x k : Nat} {r : Request} {xs ys : List Nat}

theorem adjustment_lt (g x : Nat) (pos : 0<r.modulus) :
    adjustment g x r<r.modulus := Nat.mod_lt _ pos

theorem store_mod (g x : Nat) (pos : 0<r.modulus) :
    store g x r % r.modulus=r.residue % r.modulus := by
  let N := r.modulus
  let h := g^width g N*x
  have small := Nat.mod_lt h (show 0<N from pos)
  change (h+(r.residue%N+N-h%N)%N)%N=r.residue%N
  rw [Nat.add_mod_mod,←Nat.mod_add_mod h,
    Nat.add_sub_of_le (show h%N≤r.residue%N+N by omega),Nat.add_mod_right,Nat.mod_mod]

theorem store_larger (hg : 2≤g) (positive : 0<x) (r : Request) :
    x<store g x r := by
  have rise : 1<g^width g r.modulus := by
    have := Nat.pow_lt_pow_right (show 1<g by omega)
      (show 0<width g r.modulus from (width_spec hg _).1)
    simpa using this
  have up := Nat.mul_lt_mul_of_pos_right rise positive
  rw [Nat.one_mul] at up
  exact Nat.lt_of_lt_of_le up (Nat.le_add_right _ _)

theorem Path.store_one (p : Path g xs) (hg : 2≤g) (atX : xs.headD 1=x)
    (pos : 0<r.modulus) :
    ∃ ys, Made g xs ys (store g x r) (2*width g r.modulus) :=
  p.digits hg atX (Nat.lt_of_lt_of_le (adjustment_lt g x pos) (width_spec hg _).2.1)

theorem Made.mark (h : Made g xs ys x k) (bigger : xs.headD 1<x) :
    List.Sublist (x::xs) ys := by
  obtain ⟨pre,eq⟩ := h.keep
  have atX := h.endpt
  subst ys
  cases pre with
  | nil =>
    rw [List.nil_append] at atX
    omega
  | cons y l =>
    rw [List.cons_append,List.headD_cons] at atX
    subst y
    have tail : List.IsSuffix xs (l++xs) := ⟨l,rfl⟩
    exact tail.sublist.cons_cons x

end FanIn.Star
