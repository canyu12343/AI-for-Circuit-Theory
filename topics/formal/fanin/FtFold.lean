import FtCull

/-!
An endpoint at exact size has a single residual power after the consecutive
top digits g-1. The first step isolates the case of a full parent.
-/
namespace FanIn.Tail

def Residual (g d n x : Nat) : Prop :=
  ∃ a<n, x+g^n=g^d+g^a

variable {g d n x y u z : Nat} {args : List Nat}

/-- A proper lower power is at most half the higher one. -/
theorem twice_power (hg : 2≤g) (nd : n<d) : 2*g^n ≤ g^d := by
  have h := Nat.mul_le_mul_right (g^n) hg
  rw [Nat.mul_comm g,←Nat.pow_succ] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega : 0<g) nd)

theorem Residual.scale (h : Residual g d n y) :
    Residual g (d+1) (n+1) (g*y) := by
  obtain ⟨a,ha,eq⟩ := h
  refine ⟨a+1,by omega,?_⟩
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.mul_comm g,←Nat.add_mul,←Nat.add_mul,eq]

theorem uniform_sum (eq : ∀ v ∈ args, v=u) :
    args.sum = args.length * u := by
  induction args with
  | nil => simp
  | cons v l ih =>
    have := eq v (by simp)
    rw [List.sum_cons,this,ih (fun a ha => eq _ (by simp [ha])), List.length_cons,
        Nat.succ_mul,Nat.add_comm]

theorem rest (hv : y∈args) :
    ∃ l : List Nat, l ⊆ args ∧ args.length=l.length+1 ∧ args.sum=y+l.sum := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hv
  refine ⟨l++r,?_,?_,?_⟩
  · intro v h
    simp only [List.mem_append,List.mem_cons] at h ⊢
    grind
  · simp only [List.length_append,List.length_cons]
    omega
  · simp only [List.sum_append,List.sum_cons]
    omega

theorem high_slots (hg : 2≤g) (nd : n≤d) (lg : args.length≤g)
    (cap : ∀ v ∈ args, v≤g^d)
    (near : g^(d+1)<args.sum+g^n) :
    args.length=g ∧ (∀ v ∈ args, g^d < v+g^n) := by
  have lim := Nat.pow_le_pow_right (by omega : 0<g) nd
  rw [step_power hg] at near
  have full : args.length=g := by
    apply Nat.le_antisymm lg
    apply Nat.le_of_not_lt
    intro smaller
    have := Nat.mul_le_mul_right (g^d) (show args.length≤g-1 by omega)
    have := sum_cap _ cap
    omega
  refine ⟨full,?_⟩
  intro v hv
  obtain ⟨l,s,ll,eq⟩ := rest hv
  have upper := sum_cap l (fun a ha => cap a (s ha))
  rw [show l.length=g-1 by omega] at upper
  omega

theorem one_below (hg : 2≤g) (length : args.length=g)
    (lt : args.sum<g^(d+1))
    (near : g^(d+1)<args.sum+g^n)
    (values : ∀ v ∈ args, v=g^d ∨ Residual g d n v) :
    Residual g (d+1) n args.sum := by
  have some : ∃ y ∈ args, y≠g^d := by
    apply Classical.byContradiction
    intro bad
    have eq := uniform_sum (args:=args) (u:=g^d)
      (fun v hv => Classical.byContradiction (fun ne => bad ⟨v,hv,ne⟩))
    rw [length,Nat.mul_comm,←Nat.pow_succ] at eq
    exact Nat.ne_of_lt lt eq
  obtain ⟨y,hy,neq⟩ := some
  obtain ⟨a,ha,ly⟩ := (values _ hy).resolve_left neq
  obtain ⟨l,s,ll,eq⟩ := rest hy
  have hw : l.length=g-1 := by omega
  have allfull : ∀ v ∈ l, v=g^d := by
    intro v hv
    rcases values v (s hv) with full | ⟨b,hb,lv⟩
    · exact full
    obtain ⟨r,t,lr,eq'⟩ := rest hv
    have bound : ∀ w ∈ r, w≤g^d := by
      intro w wmem
      rcases values w (s (t wmem)) with e|⟨c,hc,eqc⟩
      · omega
      have := twice_power hg hc
      omega
    have top := sum_cap r bound
    have weight : g*g^d=r.length*g^d+g^d+g^d := by
      rw [←Nat.succ_mul,←Nat.succ_mul]
      exact congrArg (· * g^d) (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (g^d),weight] at near
    have := twice_power hg ha
    have := twice_power hg hb
    omega
  have final := uniform_sum allfull
  rw [hw] at final
  refine ⟨a,ha,?_⟩
  rw [step_power hg]
  omega

theorem above_avg (ex : args.length*u<args.sum) :
    ∃ v ∈ args, u<v := by
  apply Classical.byContradiction
  intro bad
  have lim := sum_cap (z:=u) args
    (fun v hv => Nat.le_of_not_lt (fun h => bad ⟨v,hv,h⟩))
  omega

end FanIn.Tail
