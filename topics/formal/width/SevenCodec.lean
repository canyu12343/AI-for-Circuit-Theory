import SevenPlan
import SevenAffineData
namespace Safe.Seven.Check
open Gap Safe.Dual

variable {M J H X : Int} {w k l r s t i book : Nat} {g : Mesh.Grid}
  {m : Marks} {z : Mesh.Aff} {a B C d : Int}

/- A packed label has two unsigned 10-bit fields, its value at X=2
   and the increase in passing from X=2 to X=4. The shift table stores
   labels by their 7-bit identifiers. Identifier 0 denotes J. -/
def tag (book i : Nat) := (book >>> (20*i)) &&& 1048575
def fst (l : Nat) := l &&& 1023
def inc (l : Nat) := l >>> 10
def valid (l : Nat) := fst l % 2 == 1 && inc l % 2 == 0 && fst l < 512 && inc l ≤ 512
def lin (a b : Nat) (k : Nat) : Int := (a:Int) + (b:Int) * (2^k-1)
def atPower (l k : Nat) : Int := lin (fst l) (inc l) k
def decode (book : Nat) (J : Int) (k : Nat) (i : Nat) : Int :=
  let l := tag book i
  if i==0 then J else if valid l then atPower l k else 1

def fits (book i : Nat) (z : Mesh.Aff) :=
  let l := tag book i
  i != 0 && valid l && 2*z.slope+z.bias==(fst l:Int) && 2*z.slope==(inc l:Int)

def parallel {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs, y::ys => test x y && parallel test xs ys
  | _, _ => false

def mirrors (book : Nat) (p : Pair) (q : Mesh.Aff × Mesh.Aff) :=
  fits book p.1 q.1 && fits book p.2 q.2

def agrees (book : Nat) (m : Marks) (g : Mesh.Grid) :=
  tag book 1 == 1 &&
  fits book m.a g.a && fits book m.B g.B && fits book m.C g.C && fits book m.d g.d &&
  parallel (mirrors book) m.rows g.rows

theorem parallel_ok {α β : Type} {test : α → β → Bool} {xs : List α} {ys : List β}
    (h : parallel test xs ys) :
    (∀ x∈xs, ∃ y∈ys, test x y) ∧ (∀ y∈ys, ∃ x∈xs, test x y) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [parallel]
  | cons x xs ih =>
    cases ys with
    | nil => simp [parallel] at h
    | cons y ys =>
      simp only [parallel,Bool.and_eq_true] at h
      obtain ⟨f,b⟩ := ih h.2
      constructor
      · intro a ha
        rcases List.mem_cons.mp ha with e|e
        · exact ⟨y,List.mem_cons_self,e.symm ▸ h.1⟩
        obtain ⟨z,hz,t⟩ := f a e
        exact ⟨z,List.mem_cons_of_mem _ hz,t⟩
      intro a ha
      rcases List.mem_cons.mp ha with e|e
      · exact ⟨x,List.mem_cons_self,e.symm ▸ h.1⟩
      obtain ⟨z,hz,t⟩ := b a e
      exact ⟨z,List.mem_cons_of_mem _ hz,t⟩

theorem power_m (hw : 9≤w) (eq : M=2^w) : M=512*2^(w-9) :=
  eq.trans (pow_prod (m:=9) (n:=w-9) (by omega)).symm

theorem atPower_ok (k : Nat) (v : valid l) : Small (512*2^k) (atPower l k) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  have p := positive k
  have a : 0≤(inc l:Int)*(2^k-1) := Int.mul_nonneg (by omega) (by omega)
  have b := Int.mul_le_mul_of_nonneg_right (by omega : (inc l:Int)≤512)
    (show (0:Int)≤2^k-1 by omega)
  rw [Int.mul_sub 512,Int.mul_one] at b
  unfold atPower lin
  refine ⟨by omega,by omega,?_⟩
  have vi : (inc l:Int)=2*((inc l/2:Nat):Int) := by omega
  have vf : (fst l:Int)=2*((fst l/2:Nat):Int)+1 := by omega
  exact ⟨((fst l/2:Nat):Int)+((inc l/2:Nat):Int)*(2^k-1),by rw [vi,vf];grind⟩

theorem decoded (nz : i≠0) (v : valid (tag book i)) :
    decode book J k i=atPower (tag book i) k := by simp [decode,nz,v]

theorem decode_small (inst : Mesh.Instance g w M J H a B C d) (book i : Nat) :
    Small H (decode book J (w-9) i) := by
  have mh := Int.le_of_lt (Int.lt_of_le_of_lt inst.mid inst.top)
  have m := power_m inst.hw inst.eqM
  have pos := positive (w-9)
  have := inst.mid
  have := inst.top
  by_cases nz : i=0
  · subst i
    simp only [decode,beq_self_eq_true,ite_true]
    exact ⟨by omega,inst.top,inst.oj⟩
  by_cases e : valid (tag book i)
  · rw [decoded nz e]
    apply sm_increase _ _ mh
    rw [m]
    exact atPower_ok _ e
  simp [decode,nz,e]
  exact ⟨by decide,by omega,one_odd⟩

theorem decode_one (h : tag book 1=1) : decode book J k 1=1 := by
  unfold decode
  dsimp only
  rw [h]
  change (if 1==0 then J else if valid 1 then atPower 1 k else 1)=1
  have p : valid 1 := by decide
  simp [p,atPower,lin,fst,inc]

theorem decode_fit (hw : 9≤w) (f : fits book i z) :
    decode book J (w-9) i=z.eval (2^(w-8)) := by
  simp only [fits,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at f
  obtain ⟨⟨⟨nz,v⟩,u⟩,d⟩ := f
  rw [decoded nz v]
  unfold atPower lin Mesh.Aff.eval
  rw [←u,←d,show (2:Int)^(w-8)=2*2^(w-9) from
    (pow_prod (m:=1) (n:=w-9) (by omega)).symm]
  grind

theorem table_coverage (inst : Mesh.Instance g w M J H a B C d)
    (ok : agrees book m g) (x y : Int) (sx : Small M x) (sy : Small M y) (gate : Gate x y J) :
    ∃ p∈m.rows, Same (decode book J (w-9) p.1) (decode book J (w-9) p.2) x y := by
  simp only [agrees,Bool.and_eq_true] at ok
  obtain ⟨q,hq,eq⟩ := inst.cover x y sx sy gate
  obtain ⟨p,hp,fit⟩ := (parallel_ok ok.2).2 _ hq
  simp only [mirrors,Bool.and_eq_true] at fit
  exact ⟨p,hp,by rw [decode_fit inst.hw fit.1,decode_fit inst.hw fit.2];exact eq⟩

theorem table_gate (inst : Mesh.Instance g w M J H a B C d)
    (ok : agrees book m g) (p : Pair) (hp : p∈m.rows) :
    Gate (decode book J (w-9) p.1) (decode book J (w-9) p.2) J := by
  simp only [agrees,Bool.and_eq_true] at ok
  obtain ⟨q,hq,fit⟩ := (parallel_ok ok.2).1 _ hp
  simp only [mirrors,Bool.and_eq_true] at fit
  rw [decode_fit inst.hw fit.1,decode_fit inst.hw fit.2]
  exact inst.gates _ hq

#print axioms decode_small
#print axioms table_gate
end Safe.Seven.Check
