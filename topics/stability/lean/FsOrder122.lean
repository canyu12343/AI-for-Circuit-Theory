import FsDirect

/- Work in the actual residue ring of the quartic computation.
   No assumption that this modulus is prime. -/
namespace FiniteShift.Order122
open RootThree Breakpoint Tiny
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 1400000

def modulus : Nat := 768614336404564651
instance : NeZero modulus := ⟨by decide⟩
abbrev Value := Fin modulus
def base : Int := 2^122

theorem check_modulus : modulus=(2^61+1)/3 := by decide
theorem cycle : base%modulus=1 := by decide
theorem opposite : (2:Int)^61%modulus=(-1:Int)%modulus := by decide

def Residue (x : Rat) (a : Int) : Prop :=
  ∃ n : Nat, ∃ w : Int, x * (((base^n):Int):Rat)=(w:Rat) ∧ w%modulus=a%modulus

variable {x y : Rat} {a b q s : Int} {u v : Value} {N k : Nat} {f g : Poly}

theorem pow_base (n : Nat) : base^n%modulus=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ,Int.mul_emod,ih,cycle];decide

theorem Residue.cast (a : Int) : Residue (a:Rat) a := ⟨0,a,by simp,rfl⟩

theorem Residue.change (h : Residue x a) (e : a%modulus=b%modulus) : Residue x b := by
  obtain ⟨n,t,w,r⟩:=h
  exact ⟨n,t,w,r.trans e⟩

theorem Residue.reduce (h : Residue x a) : Residue x (rem modulus a).val :=
  h.change (by rw [rem_val];simp)

theorem Residue.add (h : Residue x a) (g : Residue y b) : Residue (x+y) (a+b) := by
  obtain ⟨n,t,w,r⟩:=h
  obtain ⟨m,z,u,j⟩:=g
  refine ⟨n+m,t*base^m+z*base^n,?_,?_⟩
  · rw [Int.pow_add,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,←w,←u]
    grind only
  rw [Int.add_emod,Int.mul_emod,Int.mul_emod z,pow_base,pow_base,r,j]
  simp

theorem Residue.mul (h : Residue x a) (g : Residue y b) : Residue (x*y) (a*b) := by
  obtain ⟨n,t,w,r⟩:=h
  obtain ⟨m,z,u,j⟩:=g
  refine ⟨n+m,t*z,?_,?_⟩
  · rw [Int.pow_add,Rat.intCast_mul,Rat.intCast_mul,←w,←u]
    grind only
  rw [Int.mul_emod,r,j,←Int.mul_emod]

theorem Residue.unique (h : Residue x a) (g : Residue x b) : a%modulus=b%modulus := by
  obtain ⟨n,t,w,r⟩:=h
  obtain ⟨m,z,u,j⟩:=g
  have e : t*base^m=z*base^n := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,←w,←u]
    grind only
  have d:=congrArg (fun i:Int=>i%modulus) e
  simp only [Int.mul_emod t,Int.mul_emod z,pow_base,Int.mul_one,Int.emod_emod,r,j] at d
  exact d

theorem Residue.unique_val (h : Residue x u.val) (g : Residue x v.val) : u=v := by
  simpa using rem_ext (p:=modulus) (h.unique g)

theorem tw_nat (n : Nat) : tw n=(((2:Int)^n:Int):Rat) := by
  simp [tw,Rat.zpow_natCast,Rat.intCast_pow]

theorem base_cast (n : Nat) : ((base^n:Int):Rat)=tw (122*n) := by
  rw [base,←Int.pow_mul,←tw_nat,Int.natCast_mul]
  rfl

theorem tw_period (n : Int) : Residue (tw (122*n)) 1 := by
  let d:=(-n).toNat
  let z:=(n+d).toNat
  have w : (z:Int)=n+d := by unfold z d;omega
  refine ⟨d,base^z,?_,?_⟩
  · rw [base_cast,←tw_add,base_cast,w,Int.mul_add]
  rw [pow_base]
  decide

theorem tw_mod (n : Int) (i : Nat) (e : n%122=(i:Int)%122) :
    Residue (tw n) ((2:Int)^i) := by
  let d:=n/122-(i:Int)/122
  have w : n=122*d+i := by unfold d;omega
  rw [w,tw_add,tw_nat]
  simpa only [Int.one_mul] using (tw_period d).mul (Residue.cast ((2:Int)^i))

/-- Every signed edge multiplier becomes one of the 122 unsigned powers. -/
theorem edge (h : SignedPower x) (n : Int) :
    ∃ i : Fin 122, Residue (x*tw n) ((2:Int)^i.val) := by
  obtain ⟨d,e⟩:=h
  rcases e with rfl|rfl
  · refine ⟨rem 122 (d+n),?_⟩
    change Residue (tw d*tw n) _
    rw [←tw_add]
    exact tw_mod _ _ (by rw [rem_val];omega)
  refine ⟨rem 122 (61+(d+n)),?_⟩
  have r : Residue (-1) ((2:Int)^61) :=
    (Residue.cast (-1)).change opposite.symm
  have u:=tw_mod (d+n) (rem 122 (d+n)).val (by rw [rem_val];omega)
  have t:=r.mul u
  change Residue (-tw d*tw n) _
  rw [Rat.neg_mul,←tw_add]
  rw [Rat.neg_mul,Rat.one_mul,←Int.pow_add] at t
  have b:=tw_mod (61+(d+n)) (61+(rem 122 (d+n)).val) (by rw [Int.natCast_add,rem_val];omega)
  have c:=tw_mod (61+(d+n)) (rem 122 (61+(d+n))).val (by rw [rem_val];omega)
  exact t.change (b.unique c)

def probe (s : Int) : RootThree.Seq := fun i=>tw (s*i)
def Models (s : Int) (f : Poly) (u : Value) : Prop :=
  Residue (Poly.test f (probe s)) u.val

theorem probe_scale (s : Int) (m : Mon) (f : Poly) :
    Poly.test (scaleP m f) (probe s) = m.r*tw (s*m.s)*Poly.test f (probe s) := by
  unfold scaleP
  induction f with
  | nil => simp [Poly.test]
  | cons x xs ih =>
    simp only [List.map_cons,Poly.test,Mon.test,Mon.mul_r,Mon.mul_s,ih]
    simp only [probe,Int.mul_add,tw_add]
    grind only

def step (j k : Fin 122) (u v : Value) : Value :=
  rem modulus ((2:Int)^j.val*u.val+(2:Int)^k.val*v.val)

theorem Models.step {m n : Mon} (a : Models s f u) (b : Models s g v)
    (hm : SignedPower m.r) (hn : SignedPower n.r) :
    ∃ i j : Fin 122, Models s (scaleP m f++scaleP n g) (step i j u v) := by
  obtain ⟨i,x⟩:=edge hm (s*m.s)
  obtain ⟨j,y⟩:=edge hn (s*n.s)
  refine ⟨i,j,?_⟩
  rw [Models,eval_append,probe_scale,probe_scale]
  exact ((x.mul a).add (y.mul b)).reduce


theorem specialize (n : q≠0) (small : q.natAbs≤48) (par : N%2=k%2) :
    ∃ s : Int, ((N:Int)+s*q)%122=(k:Int)%122 := by
  have nq : q%61≠0 := by omega
  obtain ⟨α,h⟩:=inverse_of_table (p:=61) _ nq (by decide)
  change (α*q)%61=1 at h
  let d:=((k:Int)-N)/2
  have f : 2*d=(k:Int)-N := by unfold d;omega
  let a:=α*q/61
  have e : α*q=1+61*a := by unfold a;omega
  refine ⟨2*d*α,?_⟩
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.dvd_iff_emod_eq_zero]
  refine ⟨d*a,?_⟩
  rw [Int.mul_assoc (2*d) α q,e]
  have h0 : 2*d*(1+61*a)=2*d+122*(d*a) := by grind only
  rw [h0]
  omega

def totalAt (k : Nat) : PolyZ → Int
  | [] => 0
  | a::p => a.1*(2:Int)^(rem 122 ((k:Int)*a.2)).val+totalAt k p

def label (k : Nat) (p : PolyZ) := rem modulus (totalAt k p)

theorem model_lifted (e : ((N:Int)+s*q)%122=(k:Int)%122) (p : PolyZ) :
    Models s (lifted p N q) (label k p) := by
  apply Residue.reduce
  induction p with
  | nil => exact Residue.cast 0
  | cons a p ih =>
    simp only [lifted,packet,List.map_cons,Poly.test,Mon.test,totalAt] at ih ⊢
    refine Residue.add ?_ ih
    simp only [probe,Rat.mul_assoc,←tw_add]
    refine (Residue.cast a.1).mul (tw_mod _ _ ?_)
    rw [rem_val,show ((122:Nat):Int)=(122:Int) by rfl,Int.emod_emod,←Int.mul_assoc s q,←Int.add_mul,
      Int.mul_emod ((N:Int)+s*q),e,←Int.mul_emod]

/-- The recursion has no unbounded quantifiers or shift assumptions. -/
def Visit (target : Value) : Nat → List Value → Prop
  | 0,E => target∈E
  | n+1,E => Visit target n E ∨ ∃ a b : Fin E.length, ∃ i j : Fin 122,
      Visit target n (step i j (E.get a) (E.get b)::E)

def decideVisit (target : Value) : (n : Nat) → (E : List Value) → Decidable (Visit target n E)
  | 0,E => by rw [Visit];infer_instance
  | n+1,E => by
    rw [Visit]
    letI : ∀ e : List Value, Decidable (Visit target n e) := decideVisit target n
    infer_instance

variable {target : Value} {E R : List Value} {t d : Nat} {A W : Cells}

theorem Visit.mono (h : Visit target t E) (le : t≤d) : Visit target d E := by
  induction d with
  | zero =>
    have e:t=0:=by omega
    subst t
    exact h
  | succ d ih =>
    by_cases e:t=d+1
    · subst t;exact h
    rw [Visit]
    exact .inl (ih (by omega))

/-- A bank used in every prefix, extended by prepending each new output. -/
inductive Run (E : List Value) : List Value → Prop
  | start : Run E []
  | push {u v : Value} {R : List Value} (prev : Run E R) (hu : u∈R++E)
      (hv : v∈R++E) (i j : Fin 122) : Run E (step i j u v::R)

theorem rewind (run : Run E R) (h : Visit target t (R++E)) :
    Visit target (R.length+t) E := by
  induction run generalizing t with
  | start => simpa using h
  | @push u v R r hu hv i j ih =>
    obtain ⟨a,ea⟩:=List.mem_iff_get.mp hu
    obtain ⟨b,eb⟩:=List.mem_iff_get.mp hv
    have x : Visit target (t+1) (R++E) := by
      rw [Visit]
      refine .inr ⟨a,b,i,j,?_⟩
      rw [ea,eb]
      exact h
    rw [List.length_cons,show R.length+1+t=R.length+(t+1) by omega]
    exact ih x

theorem project_chain (C : Chain A W) (env : ∀ x∈A,∃ y∈E,Models s x y) :
    ∃ R, Run E R ∧ R.length=W.length ∧ ∀ x∈A++W,∃ y∈R++E,Models s x y := by
  induction C with
  | start => exact ⟨[],.start,rfl,by simpa using env⟩
  | @push a b w m n prev ha hb hm hn ih =>
    obtain ⟨R,r,l,p⟩:=ih
    obtain ⟨u,mu,eu⟩:=p _ ha
    obtain ⟨v,mv,ev⟩:=p _ hb
    obtain ⟨i,j,e⟩:=eu.step ev hm hn
    refine ⟨_,.push r mu mv i j,by simp [l],?_⟩
    intro x hx
    by_cases t:x=scaleP m a ++ scaleP n b
    · subst x
      exact ⟨_,List.mem_cons_self,e⟩
    have b:x∈A++w :=
      List.mem_append.mpr ((List.mem_append.mp hx).imp_right fun a=>(List.mem_cons.mp a).resolve_left t)
    obtain ⟨y,my,h⟩:=p _ b
    exact ⟨_,List.mem_cons_of_mem _ my,h⟩

def Search (k t : Nat) (Z : List PolyZ) (goal : PolyZ) : Prop :=
  Visit (label k goal) t (Z.map (label k))

instance decSearch (k t : Nat) (Z : List PolyZ) (goal : PolyZ) :
    Decidable (Search k t Z goal) := decideVisit _ _ _

theorem search_of_chain {Z : List PolyZ} {goal : PolyZ}
    (n : q≠0) (b : q.natAbs≤48) (par : N%2=k%2)
    (C : Chain (Printed N q Z) W) (len : W.length≤t)
    (out : ∃ w∈Printed N q Z++W,Poly.Equal (lifted goal N q) w) :
    Search k t Z goal := by
  obtain ⟨s,e⟩:=specialize n b par
  have env : ∀ x∈Printed N q Z, ∃ y∈Z.map (label k),Models s x y := by
    intro x m
    obtain ⟨z,h,rfl⟩:=List.mem_map.mp m
    exact ⟨_,List.mem_map.mpr ⟨z,h,rfl⟩,model_lifted e _⟩
  obtain ⟨R,r,l,a⟩:=project_chain C env
  obtain ⟨w,m,h⟩:=out
  obtain ⟨u,mu,v⟩:=a _ m
  have g:=model_lifted e goal
  rw [Models,h.testEq] at g
  have hit : Visit (label k goal) 0 (R++Z.map (label k)) := by
    rw [Visit,g.unique_val v]
    exact mu
  exact (rewind r hit).mono (by omega)

#print axioms specialize
#print axioms search_of_chain
end FiniteShift.Order122
