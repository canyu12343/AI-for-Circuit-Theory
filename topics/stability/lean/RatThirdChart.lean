import RootThree

/-!
Nonzero rational coefficients, including 3 and its inverse.
A chart for f is the sequence giving the coefficient of residue zero in
the quotient f=1. The coefficients of other residues are its translates.
-/

namespace RootThree.Unrestricted

def flip (f : Mon) : Mon := ⟨-f.r,f.s⟩

theorem neg_nonzero {r : Rat} (h : r ≠ 0) : -r ≠ 0 := by grind only

theorem general_base {f : Mon} (nf : f.r ≠ 0) (ha : f.s ≠ 0) :
    Shift f.s (-f.r) (base f) := by
  intro n
  by_cases t : f.s ∣ n
  · have p := Int.dvd_add t (Int.dvd_refl f.s)
    unfold base
    rw [ite_eq_left t,ite_eq_left p,Int.add_ediv_of_dvd_right (Int.dvd_refl f.s),Int.ediv_self ha]
    calc
      _ = (-f.r)^(1:Int) * (-f.r)^(-(n/f.s+1)) := by rw [Rat.zpow_one]
      _ = _ := by
        rw [← Rat.zpow_add (neg_nonzero nf), show 1 + -(n/f.s+1) = -(n/f.s) by omega]
  · have p : ¬ f.s ∣ n+f.s := by
      intro d
      have := Int.dvd_sub d (Int.dvd_refl f.s)
      rw [Int.add_sub_cancel] at this
      contradiction
    rw [base_off p, base_off t, Rat.mul_zero]

structure Chart (f : Mon) (v : Seq) : Prop where
  nf : f.r ≠ 0
  step : Shift f.s f.r v
  origin : v 0=1
  off : ∀ i, ¬f.s ∣ i → v i=0

theorem negative_chart {f : Mon} (nf : f.r ≠ 0) (na : f.s ≠ 0) :
    Chart (flip f) (base f) :=
  ⟨neg_nonzero nf,general_base nf na,base_zero f,fun _ h => base_off h⟩

theorem positive_chart {f : Mon} (nf : f.r ≠ 0) (na : f.s ≠ 0) :
    Chart f (base (flip f)) := by
  have t := negative_chart (f:=flip f) (neg_nonzero nf) na
  have eq : flip (flip f) = f := by
    unfold flip
    simp only [Rat.neg_neg]
  rw [eq] at t
  exact t

theorem Chart.mono {f : Mon} {v : Seq} (p : Chart f v) : f.act v=v :=
  Shift.act p.step

theorem Chart.independent {f x : Mon} {v : Seq} {u w : Rat} (p : Chart f v)
    (nx : x.r ≠ 0) (away : ¬f.s ∣ x.s)
    (e : ∀ i, u*v i + w*x.act v i=0) : u=0 ∧ w=0 := by
  have s := e 0
  have t := e (-x.s)
  rw [p.origin,Mon.act,Int.zero_add,p.off _ away] at s
  rw [Mon.act,show -x.s+x.s=0 by omega, p.origin,
      p.off _ (fun h => away (Int.dvd_neg.mp h))] at t
  have z : w*x.r=0 := by grind only
  exact ⟨by grind only,(Rat.mul_eq_zero.mp z).resolve_right nx⟩

/-- In the quotient f=1, y acts as r times x. -/
def Along (f x y : Mon) (r : Rat) : Prop :=
  ∃ m : Int, y.s=x.s+f.s*m ∧ y.r=r*x.r*f.r^m

namespace Along

variable {f x y : Mon} {v : Seq} {r : Rat}

theorem aligned (nf : f.r ≠ 0) (nx : x.r ≠ 0) (d : f.s ∣ y.s-x.s) :
    ∃ r : Rat, Along f x y r := by
  obtain ⟨m,em⟩ := d
  have nz := prod_ne nx (pow_ne nf m)
  have c := Rat.inv_mul_cancel _ nz
  refine ⟨y.r*(x.r*f.r^m)⁻¹,m,by omega,?_⟩
  rw [Rat.mul_assoc _ x.r, Rat.mul_assoc, c, Rat.mul_one]

theorem scalar (nf : f.r ≠ 0) (d : f.s ∣ y.s) : ∃ r : Rat, Along f 1 y r := by
  exact aligned nf (by rw [Mon.one_r];grind only) (by rw [Mon.one_s,Int.sub_zero];exact d)

theorem acts (p : Along f x y r) (hf : Chart f v) :
    y.act v = Mon.scale r (x.act v) := by
  obtain ⟨m,em,rm⟩ := p
  funext n
  simp only [Mon.act, Mon.scale, em,rm]
  rw [show n+(x.s+f.s*m)=n+x.s+f.s*m by omega, Rat.mul_assoc _ (f.r^m),
      hf.step.iter hf.nf, Rat.mul_assoc]

theorem as_scalar (p : Along f 1 y r) (hf : Chart f v) :
    y.act v = Mon.scale r v := by
  have t := p.acts hf
  have u : (1:Mon).act v=v := by
    funext n
    simp only [Mon.act,Mon.one_r,Mon.one_s,Int.add_zero,Rat.one_mul]
  rw [u] at t
  exact t

theorem power (p : Along (flip f) 1 y 1) : PowerOfNeg f y := by
  obtain ⟨m,em,rm⟩ := p
  simp only [Mon.one_r,Mon.one_s,flip,Int.zero_add,Rat.one_mul] at em rm
  exact ⟨m,em,rm⟩

theorem even_sign {x : Rat} {i : Int} (nx : x≠0) (hi : i%2=0) :
    (-x)^i=x^i := by
  have e : (-x)^(2:Int) = x^(2:Int) := by
    rw [show (2:Int)=1+1 by omega,Rat.zpow_add_one (neg_nonzero nx),Rat.zpow_one,
        Rat.zpow_add_one nx,Rat.zpow_one]
    grind only
  rw [show i=2*(i/2) by omega,pow_mul (neg_nonzero nx),pow_mul nx,e]

theorem odd_sign {x : Rat} {i : Int} (nx : x≠0) (hi : i%2≠0) :
    (-x)^i= -(x^i) := by
  rw [show i=i-1+1 by omega,Rat.zpow_add_one (neg_nonzero nx),Rat.zpow_add_one nx,
      even_sign nx (by omega)]
  grind only

theorem turned (p : Along (flip f) x y r) (nf : f.r≠0) :
    Along f x y r ∨ Along f x y (-r) := by
  obtain ⟨m,e,t⟩ := p
  change y.r=r*x.r*(-f.r)^m at t
  by_cases hm : m%2=0
  · rw [even_sign nf hm] at t
    exact .inl ⟨m,e,t⟩
  · rw [odd_sign nf hm] at t
    exact .inr ⟨m,e,by grind only⟩

theorem square_turned (p : Along (flip f) 1 (x*x) r) (nf : f.r≠0)
    (away : ¬f.s ∣ x.s) : Along f 1 (x*x) (-r) := by
  obtain ⟨m,e,t⟩ := p
  change (x*x).r=r*(1:Mon).r*(-f.r)^m at t
  have hm : m%2≠0 := by
    intro z
    have s : x.s+x.s=f.s*m := by
      simpa only [Mon.mul_s,Mon.one_s,flip,Int.zero_add] using e
    apply away
    refine ⟨m/2,?_⟩
    have d : f.s*m = f.s*(m/2)+f.s*(m/2) := by
      calc
        _ = f.s*((m/2)+(m/2)) := congrArg (f.s * ·) (by omega)
        _ = _ := Int.mul_add ..
    omega
  rw [odd_sign nf hm] at t
  exact ⟨m,e,by grind only⟩

end Along

theorem act_comm (x y : Mon) (v : Seq) :
    x.act (y.act v)=y.act (x.act v) := by
  rw [← Mon.act_mul,Mon.mul_comm,Mon.act_mul]

end RootThree.Unrestricted
