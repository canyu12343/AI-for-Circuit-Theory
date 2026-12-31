import QfSlots

/- One choice of slopes works simultaneously for every sufficiently
   light equation over the same helper variables, including equations
   with different private exponents. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open RootThree

abbrev Row := List (Slot Nat)
abbrev PolyZ := List (Int × Int)

def Wide1 (w : Row) : Prop :=
  ∀ x∈w, 0≤x.e ∧ x.e≤1 ∧ ∀ j, 0≤x.d j ∧ x.d j≤1

structure Request (r : List Nat) (N L : Nat) (u : Vec Nat) where
  w : Row
  s : Int
  bin : Wide1 w
  cap : ∀ z,energy w Slot.a (index r N s u) z ≤ 2^L
  zero : evalPow w Slot.a (index r N s u)=0

def Universal (r : List Nat) (N L : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat) :=
  ∀ w s, Wide1 w →
    (∀ z,energy w Slot.a (index r N s u) z ≤ 2^L) →
    evalPow w Slot.a (index r N s u)=0 →
    ∃ t,Poly.Equal (packet w Slot.a (index r N s u) (index r q t v)) []

variable {r : List Nat} {k L N M : Nat} {u v : Vec Nat} {q : Int}

theorem universal (u : Vec Nat) (nd : r.Nodup) (len : r.length ≤ k)
    (large : (k+1)*(2*L)*size k<N) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤size k ∧ ∃ v,Universal r N L u q v := by
  have sm : Narrow (Request.w (r:=r) (N:=N) (L:=L) (u:=u)) r := by
    intro i x hx y hy
    obtain ⟨a,b,xx⟩:=i.bin _ hx
    obtain ⟨c,d,yy⟩:=i.bin _ hy
    refine ⟨by omega,fun j _ => ?_⟩
    have:=xx j;have:=yy j;omega
  obtain ⟨q,z,b,t,v,h⟩:=lift_slots Request.w Request.s u nd len sm large Request.cap Request.zero
  exact ⟨q,z,b,v,fun w s a d e => ⟨_,h ⟨w,s,a,d,e⟩⟩⟩

def neutral (p : PolyZ) : Row :=
  p.map (fun x => ⟨x.1,x.2,0,fun _=>0⟩)

def atN (p : PolyZ) (N : Nat) := evalPow p Prod.fst (fun x => (N:Int)*x.2)

def lifted (p : PolyZ) (N : Nat) (q : Int) :=
  packet p Prod.fst (fun x => (N:Int)*x.2) (fun x => q*x.2)

/-- A sparse integral Laurent polynomial, given by coefficient/exponent pairs.
    Nonnegative exponents are not required. -/
def Height (p : PolyZ) (M : Nat) :=
  (p.map Prod.snd).Nodup ∧ ∀ x∈p,x.1.natAbs ≤ M

def val (r : List Nat) (N : Nat) (u : Vec Nat) (w : Row) :=
  evalPow w Slot.a (index r N 0 u)

def liftedRow (r : List Nat) (N : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat) (w : Row) :=
  packet w Slot.a (index r N 0 u) (index r q 0 v)

def BoundRow (r : List Nat) (N : Nat) (u : Vec Nat) (w : Row) (h B : Nat) : Prop :=
  (∀ x∈w,x.e=0 ∧ (∀ j,0≤x.d j ∧ x.d j≤1) ∧ (∀ j,h≤j → x.d j=0)) ∧
  (∀ z,energy w Slot.a (index r N 0 u) z ≤ B)

theorem dot_z (r : List Nat) (u : Vec Nat) : dot r (fun _ => 0) u=0 := by
  induction r <;> simp_all [dot]

@[simp] theorem neutral_idx (r : List Nat) (n t : Int) (u : Vec Nat) (a d : Int) :
    index r n t u ⟨a,d,0,fun _=>0⟩=n*d := by
  simp [index,affine,dot_z]

@[simp] theorem neutral_val (r : List Nat) (N : Nat) (u : Vec Nat) (p : PolyZ) :
    val r N u (neutral p)=atN p N := by
  simp [val,atN,neutral,evalPow,sigma_map]

@[simp] theorem neutral_lift (r : List Nat) (N : Nat) (u : Vec Nat) (q : Int) (v : Vec Nat) (p : PolyZ) :
    liftedRow r N u q v (neutral p)=lifted p N q := by
  simp [liftedRow,lifted,neutral,packet,Function.comp_def]


theorem energy_nil {S : Type} (a p : S→Int) (z : Int) : energy [] a p z = 0 := rfl

theorem energy_cons {S : Type} (x : S) (s : List S) (a p : S→Int) (z : Int) :
    energy (x::s) a p z = (if p x=z then (a x).natAbs else 0)+energy s a p z :=
  by simp [energy]

theorem energy_append {S : Type} (s t : List S) (a p : S→Int) (z : Int) :
    energy (s++t) a p z=energy s a p z +energy t a p z := by simp [energy]

theorem energy_miss {S : Type} {s : List S} {a p : S→Int} {z : Int}
    (h : ∀ i∈s, p i≠z) : energy s a p z=0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [energy_cons,ih (fun t m => h t (List.mem_cons_of_mem _ m)),
      ite_eq_right (h _ List.mem_cons_self)]

theorem poly_energy {p : PolyZ} (hp : Height p M) (npos : 0<N) (z : Int) :
    energy p Prod.fst (fun x => (N:Int)*x.2) z ≤ M := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨h,c⟩ := hp
    obtain ⟨u,v⟩:=List.nodup_cons.mp h
    rw [energy_cons]
    split
    next e =>
      have a : ∀ y∈xs, (N:Int)*y.2≠z := by
        intro y m f
        have d : x.2=y.2 := Int.eq_of_mul_eq_mul_left (by omega : (N:Int)≠0) (e.trans f.symm)
        exact u (List.mem_map.mpr ⟨y,m,d.symm⟩)
      rw [energy_miss a,Nat.add_zero]
      exact c x List.mem_cons_self
    rw [Nat.zero_add];exact ih ⟨v,fun t ht => c t (List.mem_cons_of_mem _ ht)⟩

theorem neutral_bound {p : PolyZ} (r : List Nat) (u : Vec Nat) (h : Nat)
    (hp : Height p M) (npos : 0<N) : BoundRow r N u (neutral p) h M := by
  constructor
  · intro x m
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp m
    simp
  intro z
  simpa [energy,neutral,Function.comp_def] using poly_energy hp npos z

theorem BoundRow.mono {w : Row} {h h' B B' : Nat}
    (b : BoundRow r N u w h B) (hh : h≤h') (bb : B≤B') : BoundRow r N u w h' B' := by
  refine ⟨?_,fun z=>Nat.le_trans (b.2 z) bb⟩
  intro x m
  obtain ⟨a,c,d⟩:=b.1 _ m
  exact ⟨a,c,fun j hj=>d _ (by omega)⟩

structure Mult where
  sign : Int
  b : Int
  unit : sign=1 ∨ sign= -1
  bit : b=0 ∨ b=1

def Mult.rat (m : Mult) (z : Int) : Rat := (m.sign:Rat)*tw (m.b*z)

def Mult.asMon (m : Mult) (s t : Int) : Mon := ⟨m.rat s,m.b*t⟩

theorem Mult.signed (m : Mult) (z : Int) : SignedPower (m.rat z) := by
  refine ⟨m.b*z,?_⟩
  rcases m.unit with h|h <;> simp [h,rat,tw] <;> grind

def bump (m : Mult) (j : Option Nat) (x : Slot Nat) : Slot Nat :=
  {a:=m.sign*x.a,c:=x.c,
   e:=x.e+(if j=none then m.b else 0),
   d:=fun t => x.d t+(if j=some t then m.b else 0)}

def pick (j : Option Nat) (z : Int) (v : Vec Nat) : Int :=
  match j with
  | none => z
  | some t => v t

def ShiftAt (r : List Nat) (j : Option Nat) := ∀ n,j=some n→n∈r

def bumpRow (w : Row) (m : Mult) (j : Option Nat) := w.map (bump m j)

theorem dot_plus (r : List Nat) (a b u : Vec Nat) :
    dot r (fun j => a j+b j) u=dot r a u+dot r b u := by
  induction r with
  | nil => rfl
  | cons j r h => simp only [dot,h];grind

theorem dot_hit (r : List Nat) (j : Nat) (v : Vec Nat) (nd : r.Nodup) (x : Int) :
    dot r (fun t=>if j=t then x else 0) v = if j∈r then x*v j else 0 := by
  induction r with
  | nil => simp [dot]
  | cons k r ih =>
    obtain ⟨a,b⟩:=List.nodup_cons.mp nd
    rw [dot,ih b]
    by_cases h:j=k
    · subst k;simp [a]
    simp [h]

theorem bump_idx {j : Option Nat} (hj : ShiftAt r j) (nd : r.Nodup)
    (n z : Int) (u : Vec Nat) (m : Mult) (x : Slot Nat) :
    index r n z u (bump m j x)=m.b*pick j z u+index r n z u x := by
  unfold index affine
  simp only [bump,dot_plus]
  cases j with
  | none => simp [dot_z,pick];grind
  | some i =>
    simp only [Option.some.injEq,pick,reduceCtorEq,↓reduceIte,dot_hit _ _ _ nd,
      ite_eq_left (hj i rfl)]
    grind

variable {w : Row} {j : Option Nat} {h B : Nat}

theorem BoundRow.base (b : BoundRow r N u w h B) (s n : Int) (v : Vec Nat)
    {x : Slot Nat} (hx : x∈w) : index r n s v x=index r n 0 v x := by
  simp [index,affine,(b.1 x hx).1]

theorem BoundRow.eval (b : BoundRow r N u w h B) (s : Int) :
    evalPow w Slot.a (index r N s u)=val r N u w :=
  sigma_congr (fun _ hx => by rw [b.base s _ _ hx])

theorem BoundRow.poly (b : BoundRow r N u w h B) (s t : Int) :
    packet w Slot.a (index r N s u) (index r q t v) = liftedRow r N u q v w := by
  refine List.map_congr_left ?_
  intro x hx
  rw [b.base s _ _ hx,b.base t _ _ hx]

theorem BoundRow.shift_energy (b : BoundRow r N u w h B) (m : Mult)
    (hj : ShiftAt r j) (nd : r.Nodup) (s z : Int) :
    energy (bumpRow w m j) Slot.a (index r N s u) z≤B := by
  refine Nat.le_trans ?_ (b.2 (z-m.b*pick j s u))
  apply Nat.le_of_eq
  simp only [bumpRow,energy,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,bump_idx hj nd,b.base s _ _ hx]
  have e : m.b*pick j s u+index r N 0 u x=z ↔ index r N 0 u x=z-m.b*pick j s u := by omega
  rcases m.unit with h|h <;> simp [e,bump,h]

theorem BoundRow.shift_eval (b : BoundRow r N u w h B) (m : Mult)
    (hj : ShiftAt r j) (nd : r.Nodup) (s : Int) :
    evalPow (bumpRow w m j) Slot.a (index r N s u) =
      m.rat (pick j s u)*val r N u w := by
  simp only [evalPow,bumpRow,sigma_map,bump_idx hj nd,tw_add,val,←sigma_mul]
  refine sigma_congr ?_
  intro x hx
  rw [b.base s _ _ hx]
  simp only [bump,Mult.rat,Rat.intCast_mul]
  grind only

def scaleP (m : Mon) (p : Poly) := p.map (fun x => m*x)

theorem BoundRow.shift_poly (b : BoundRow r N u w h B) (m : Mult)
    (hj : ShiftAt r j) (nd : r.Nodup) (s t : Int) :
    packet (bumpRow w m j) Slot.a (index r N s u) (index r q t v) =
      scaleP (m.asMon (pick j s u) (pick j t v)) (liftedRow r N u q v w) := by
  simp only [bumpRow,liftedRow,packet,scaleP,List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,bump_idx hj nd,b.base s _ _ hx,b.base t _ _ hx,tw_add]
  change Mon.mk _ _=Mon.mk _ _
  simp only [bump,Mult.asMon,Mult.rat,Rat.intCast_mul]
  congr 1
  grind only

theorem BoundRow.wide (b : BoundRow r N u w h B) (m : Mult) : Wide1 (bumpRow w m none) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  obtain ⟨f,a,_⟩:=b.1 y hy
  have k:=m.bit
  simp only [bump,f,↓reduceIte,reduceCtorEq,Int.zero_add,Int.add_zero]
  exact ⟨by omega,by omega,a⟩

theorem BoundRow.shift_aux (b : BoundRow r N u w h B) (m : Mult)
    (g : h∈r) (nd : r.Nodup) : BoundRow r N u (bumpRow w m (some h)) (h+1) B := by
  refine ⟨?_,b.shift_energy m (by intro n e;cases e;exact g) nd 0⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  obtain ⟨f,a,c⟩:=b.1 _ hy
  simp only [bump,f,↓reduceIte,reduceCtorEq,Int.add_zero,Option.some.injEq]
  refine ⟨True.intro,?_,?_⟩
  · intro i
    have :=m.bit
    by_cases e:h=i
    · rw [ite_eq_left e,c i (by omega)];omega
    rw [ite_eq_right e,Int.add_zero];exact a _
  intro i l
  rw [ite_eq_right (by omega),c _ (by omega)];rfl


theorem BoundRow.append {w' : Row} {B' : Nat} (a : BoundRow r N u w h B)
    (b : BoundRow r N u w' h B') : BoundRow r N u (w++w') h (B+B') := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (a.1 x) (b.1 x),?_⟩
  intro z
  rw [energy_append]
  exact Nat.add_le_add (a.2 _) (b.2 _)

theorem Wide1.append {w w' : Row} (a : Wide1 w) (b : Wide1 w') : Wide1 (w++w') :=
  fun x hx => (List.mem_append.mp hx).elim (a x) (b x)

def minus : Mult := ⟨-1,0,.inr rfl,.inl rfl⟩

theorem pcoeff_append (a b : Poly) (z : Int) :
    Poly.coeff (a++b) z=Poly.coeff a z + Poly.coeff b z := by
  unfold Poly.coeff
  induction a with
  | nil => simp [Poly.test,Rat.zero_add]
  | cons x a ih => simp only [List.cons_append,Poly.test,ih,Rat.add_assoc]

theorem pcoeff_scale (a : Poly) (m : Mon) (z : Int) :
    Poly.coeff (scaleP m a) z = m.r*Poly.coeff a (z-m.s) := by
  unfold Poly.coeff scaleP
  induction a with
  | nil => simp [Poly.test,Rat.mul_zero]
  | cons x a ih =>
    simp only [List.map_cons,Poly.test,ih,Mon.test,Poly.atExp,Mon.mul_r,Mon.mul_s,
      show m.s+x.s=z ↔ x.s=z-m.s by omega]
    grind only

theorem cancel_rhs (a b c : Poly) (s t : Int)
    (e : Poly.Equal ((a++b)++scaleP (minus.asMon s t) c) []) : Poly.Equal c (a++b) := by
  intro z
  have w:=e z
  rw [pcoeff_append,pcoeff_scale] at w
  have f : (minus.asMon s t).r= -1 := by simp [Mult.asMon,Mult.rat,minus]
  have g : (minus.asMon s t).s=0 := by simp [Mult.asMon,minus]
  rw [f,g,Int.sub_zero] at w
  change _=0 at w
  grind only

theorem packet_append (x y : Row) (a p q : Slot Nat→Int) :
    packet (x++y) a p q=packet x a p q ++ packet y a p q := by simp [packet]

theorem evalPow_append (x y : Row) (a p : Slot Nat→Int) :
    evalPow (x++y) a p = evalPow x a p + evalPow y a p := sigma_append ..


theorem universal_output {a b d : Row} {C : Nat}
    (all : Universal r N L u q v) (nd : r.Nodup)
    (ha : BoundRow r N u a h B) (hb : BoundRow r N u b h B)
    (hd : BoundRow r N u d h C) (cap : B+B+C ≤ 2^L)
    (x y : Mult) (s : Int)
    (eq : x.rat s * val r N u a + y.rat s * val r N u b = val r N u d) :
    ∃ t,Poly.Equal (liftedRow r N u q v d)
      (scaleP (x.asMon s t) (liftedRow r N u q v a) ++
       scaleP (y.asMon s t) (liftedRow r N u q v b)) := by
  have p : ShiftAt r none := by intro i e;cases e
  let z:=bumpRow a x none ++ bumpRow b y none ++ bumpRow d minus none
  have wide : Wide1 z := ((ha.wide x).append (hb.wide y)).append (hd.wide minus)
  have light : ∀ i,energy z Slot.a (index r N s u) i ≤ 2^L := by
    intro i; unfold z
    rw [energy_append,energy_append]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (ha.shift_energy _ p nd s _)
      (hb.shift_energy _ p nd s _)) (hd.shift_energy _ p nd s _)) cap
  have zero : evalPow z Slot.a (index r N s u)=0 := by
    unfold z
    rw [evalPow_append,evalPow_append,ha.shift_eval _ p nd,hb.shift_eval _ p nd,
      hd.shift_eval _ p nd]
    simp only [pick,eq]
    have mz:minus.rat s= -1 := by simp [minus,Mult.rat]
    rw [mz];grind only
  obtain ⟨t,he⟩:=all z s wide light zero
  unfold z at he
  rw [packet_append,packet_append,ha.shift_poly _ p nd,hb.shift_poly _ p nd,
      hd.shift_poly _ p nd] at he
  exact ⟨t,cancel_rhs _ _ _ s t he⟩

theorem build_aux {a b : Row}
    (nd : r.Nodup) (g : h∈r) (ha : BoundRow r N u a h B) (hb : BoundRow r N u b h B)
    (x y : Mult) (q : Int) (v : Vec Nat) :
    ∃ d, BoundRow r N u d (h+1) (B+B) ∧
      val r N u d=x.rat (u h)*val r N u a + y.rat (u h)*val r N u b ∧
      liftedRow r N u q v d =
         scaleP (x.asMon (u h) (v h)) (liftedRow r N u q v a) ++
         scaleP (y.asMon (u h) (v h)) (liftedRow r N u q v b) := by
  have p : ShiftAt r (some h) := by intro i e; cases e;exact g
  refine ⟨_,(ha.shift_aux x g nd).append (hb.shift_aux y g nd),?_,?_⟩
  · unfold val
    rw [evalPow_append,ha.shift_eval _ p nd,hb.shift_eval _ p nd]
    rfl
  unfold liftedRow
  rw [packet_append,ha.shift_poly _ p nd,hb.shift_poly _ p nd]
  rfl

#print axioms universal
#print axioms universal_output
end Breakpoint
