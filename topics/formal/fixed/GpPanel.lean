import GpDigits

namespace Fixed.Tri.Provide
open Build

theorem first {d : Nat} (h : 0<d) : RealGate 1 1 (F d) := by
  simpa only [F,Int.mul_one] using readout _ _ Odd.one Odd.one h

theorem joined {l r : Int} {d : Nat} (a : Odd l) (b : Odd r) (h : 0<d) :
    RealGate l r (l+2^d*r) := readout _ _ a b h

theorem pair_eval {u v : Nat} (h : u≤v) :
    2^u*F (v-u)=2^u+2^v := by
  rw [F,Int.mul_add,Int.mul_one,←Int.pow_add,Nat.add_sub_of_le h]

theorem pair_eval' (u v : Nat) : 2^u * F v = 2^u+2^(u+v) := by
  rw [F,Int.mul_add,Int.mul_one,Int.pow_add]

def duo (m t k : Nat) := F (z m t (k+1)-z m t k)
def lo (m t : Nat) := F (p m t)+2^z m t 0*duo m t 0
def hi (m t : Nat) := duo m t 2+2^(z m t 4-z m t 2)*duo m t 4
def panel (m t : Nat) : Panel :=
  ⟨duo m t 0,duo m t 2,duo m t 4,lo m t,hi m t,C m t⟩

theorem z24 (m t : Nat) : z m t 2<z m t 4 :=
  Nat.lt_trans (z_step m t 2) (z_step m t 3)

theorem z2 (m t : Nat) : 0<z m t 2 :=
  Nat.lt_trans (Nat.lt_trans (z_start m t) (z_step m t 0)) (z_step m t 1)

theorem closed (m t : Nat) : C m t = lo m t+2^z m t 2*hi m t := by
  rw [lo,hi,Int.mul_add,←Int.mul_assoc (2^z m t 2),
    ←Int.pow_add,Nat.add_sub_of_le (Nat.le_of_lt (z24 m t))]
  unfold duo
  rw [pair_eval (Nat.le_of_lt (z_step m t 0)),pair_eval (Nat.le_of_lt (z_step m t 2)),
    pair_eval (Nat.le_of_lt (z_step m t 4))]
  simp only [C,cal,binary_cons,binary_nil,Int.pow_zero,Int.add_zero,F,Int.add_assoc]
  <;> rfl

theorem duo_gate (m t k : Nat) : RealGate 1 1 (duo m t k) :=
  first (Nat.sub_pos_of_lt (z_step m t k))

theorem panel_run (m t : Nat) : (panel m t).Run RealGate (F (p m t)) := by
  have a := duo_gate m t 0
  have b := duo_gate m t 2
  have c := duo_gate m t 4
  have u : RealGate (F (p m t)) (duo m t 0) (lo m t) :=
    joined (first (seed_pos m (owner t))).out a.out (z_start m t)
  have v : RealGate (duo m t 2) (duo m t 4) (hi m t) :=
    joined b.out c.out (Nat.sub_pos_of_lt (z24 m t))
  have w : RealGate (lo m t) (hi m t) (C m t) := by
    rw [closed]
    exact joined u.out v.out (z2 m t)
  exact ⟨a,b,c,u,v,w⟩

theorem part {a b : Int} (u : Odd a) (v : Odd b) (k : Nat) :
    a≤a+2^k*b ∧ b≤a+2^k*b := by
  have p : 0<(2:Int)^k*b := Int.mul_pos (Int.pow_pos (by decide)) v.pos
  have h : b≤2^k*b := Int.le_of_dvd p ⟨_,Int.mul_comm _ _⟩
  have := u.pos
  omega

theorem panel_range {m t : Nat} {x : Int} (h : (panel m t).Hits x) :
    Odd x ∧ x≤C m t := by
  have p := panel_run m t
  have a : duo m t 0≤lo m t := (part p.l.fst p.one.out (z m t 0)).2
  have b : duo m t 2≤hi m t ∧ duo m t 4≤hi m t :=
    part p.two.out p.three.out (z m t 4-z m t 2)
  have d : lo m t≤C m t ∧ hi m t≤C m t := by
    rw [closed]
    exact part p.l.out p.r.out (z m t 2)
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨p.one.out,Int.le_trans a d.1⟩
  · exact ⟨p.two.out,Int.le_trans b.1 d.2⟩
  · exact ⟨p.three.out,Int.le_trans b.2 d.2⟩
  · exact ⟨p.l.out,d.1⟩
  · exact ⟨p.r.out,d.2⟩
  exact ⟨p.o.out,Int.le_refl _⟩

#print axioms panel_run
#print axioms panel_range
end Fixed.Tri.Provide
