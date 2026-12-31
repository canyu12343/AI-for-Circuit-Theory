import FsResidue

/- The finite state is a length-p vector over three residues. Formal
   equality is tested on a whole congruence class before reducing the
   rational value. Thus even a formal sum with nondyadic cancelling
   individual entries is covered. -/
namespace FiniteShift
open RootThree Breakpoint
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500

abbrev State (p : Nat) := Fin p → Fin 3

variable {p : Nat} [NeZero p] {u v w : State p} {f g h : Poly}
    {a b : Mon} {α q : Int} {G : Cells}

def subIdx (i j : Fin p) := rem p ((i.val:Int)-j.val)

def op (s t : Bool) (j k : Fin p) (u v : State p) : State p :=
  fun i => rem 3 (unit s * (u (subIdx i j)).val + unit t * (v (subIdx i k)).val)

def origin (p : Nat) [NeZero p] : State p :=
  fun i => rem 3 (if rem p 0=i then 1 else 0)

inductive Build (p : Nat) [NeZero p] : List (State p) → Prop
  | root : Build p [origin p]
  | step {l : List (State p)} {u v : State p} (prior : Build p l)
      (hu : u∈l) (hv : v∈l) (s t : Bool) (j k : Fin p) :
      Build p (op s t j k u v::l)

def bucket (α : Int) (i : Fin p) : RootThree.Seq :=
  fun z => if rem p (α*z)=i then 1 else 0

def Represents (α : Int) (f : Poly) (u : State p) : Prop :=
  ∀ i, Red (Poly.test f (bucket α i)) (u i).val

theorem Represents.unique (hu : Represents α f u) (hv : Represents α f v) : u=v := by
  funext i
  have w := rem_ext (p:=3) ((hu i).unique (hv i))
  simpa using w

theorem Represents.one (α : Int) : Represents α [1] (origin p) := by
  intro i
  apply Red.reduce
  change Red ((1:Rat) * (bucket α i) 0 + 0) _
  simp only [bucket,Int.mul_zero,Rat.one_mul,Rat.add_zero]
  split <;> apply Red.cast

theorem eval_append (f g : Poly) (s : RootThree.Seq) :
    Poly.test (f++g) s = Poly.test f s + Poly.test g s := by
  induction f with
  | nil => simp [Poly.test,Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append,Poly.test,ih,Rat.add_assoc]

theorem eval_shift (f : Poly) (a : Mon) (α : Int) (i : Fin p) :
    Poly.test (scaleP a f) (bucket α i) =
      a.r * Poly.test f (bucket α (subIdx i (rem p (α*a.s)))) := by
  unfold scaleP
  induction f with
  | nil => simp [Poly.test]
  | cons x xs ih =>
    simp only [List.map_cons,Poly.test,Mon.test,Mon.mul_r,Mon.mul_s,ih]
    have e : bucket α i (a.s+x.s) = bucket α (subIdx i (rem p (α*a.s))) x.s := by
      simp only [bucket,subIdx,Int.mul_add,rem_add_eq]
      rfl
    rw [e,Rat.mul_add,Rat.mul_assoc]

theorem Represents.step (hu : Represents α f u) (hv : Represents α g v)
    (ha : SignedPower a.r) (hb : SignedPower b.r)
    (eq : Poly.Equal h (scaleP a f ++ scaleP b g)) :
    ∃ s t : Bool, ∃ j k : Fin p, Represents α h (op s t j k u v) := by
  obtain ⟨s,es⟩:=red_signed ha
  obtain ⟨t,et⟩:=red_signed hb
  refine ⟨s,t,rem p (α*a.s),rem p (α*b.s),?_⟩
  intro i
  rw [eq.testEq,eval_append,eval_shift,eval_shift]
  exact ((es.mul (hu _)).add (et.mul (hv _))).reduce

theorem project (p : Nat) [NeZero p] (α : Int) (hg : Formal G) :
    ∃ L : List (State p), Build p L ∧ L.length=G.length ∧
      ∀ f∈G, ∃ u∈L, Represents α f u := by
  induction hg with
  | base =>
    refine ⟨_,.root,rfl,?_⟩
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    exact ⟨_,List.mem_cons_self,Represents.one _⟩
  | @step l x y out a b prev hx hy ha hb eq nz ih =>
    obtain ⟨L,ok,len,models⟩:=ih
    obtain ⟨u,mu,eu⟩:=models x hx
    obtain ⟨v,mv,ev⟩:=models y hy
    obtain ⟨s,t,j,k,r⟩:=eu.step ev ha hb eq
    refine ⟨_,.step ok mu mv s t j k,by simp [len],?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|m
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨z,mz,ez⟩:=models _ m
    exact ⟨z,List.mem_cons_of_mem _ mz,ez⟩

def scalar (e : Nat) (i : Fin p) : PolyZ → Int
  | [] => 0
  | x::xs => (if rem p x.2=i then x.1 * parity ((e:Int)*x.2) else 0) + scalar e i xs

def image (p : Nat) [NeZero p] (e : Nat) (z : PolyZ) : State p :=
  fun i => rem 3 (scalar e i z)

def Inv (p : Nat) (α q : Int) := (α*q)%(p:Int)=1%(p:Int)

theorem Inv.index (h : Inv p α q) (j : Int) : rem p (α*(q*j))=rem p j := by
  unfold Inv at h
  apply rem_ext
  rw [←Int.mul_assoc,Int.mul_emod,h,←Int.mul_emod,Int.one_mul]

theorem parity_mul (n : Nat) (j : Int) :
    parity ((n:Int)*j) = parity (((n%2:Nat):Int)*j) := by
  unfold parity
  have h : ((n%2:Nat):Int) = (n:Int)%2 := by omega
  rw [h,Int.mul_emod (n:Int) j 2,Int.mul_emod ((n:Int)%2) j 2,Int.emod_emod]

theorem red_image (z : PolyZ) (N : Nat) (hp : Inv p α q) (i : Fin p) :
    Red (Poly.test (lifted z N q) (bucket α i)) (scalar (N%2) i z) := by
  induction z with
  | nil => exact Red.cast 0
  | cons x xs ih =>
    simp only [lifted,packet,List.map_cons,Poly.test,Mon.test,scalar] at ih ⊢
    apply Red.add _ ih
    unfold bucket
    rw [hp.index]
    split
    · rw [Rat.mul_one,←parity_mul]
      exact (Red.cast x.1).mul (red_tw _)
    rw [Rat.mul_zero]
    exact Red.cast 0

theorem image_lifted (z : PolyZ) (N : Nat) (hp : Inv p α q) :
    Represents α (lifted z N q) (image p (N%2) z) :=
  fun i => (red_image z N hp i).reduce

#print axioms project
#print axioms image_lifted
end FiniteShift
