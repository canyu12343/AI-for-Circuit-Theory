import QfCarry
import QfPrivate
import RootForms

/- A row is a whole monomial slot, with helper coordinates shared by all
   outputs and one private coordinate. Numeric exponents may be negative. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000
open RootThree
variable {I J K : Type}

structure Slot (K : Type) where
  a : Int
  c : Int
  e : Int
  d : K → Int

def index (r : List K) (n z : Int) (u : Vec K) (x : Slot K) :=
  affine r x.d x.c x.e n z u

theorem dot_fsub (r : List K) (a b u : Vec K) :
    dot r (fun j => a j-b j) u=dot r a u-dot r b u := by
  induction r with
  | nil => rfl
  | cons j r h => simp only [dot,h];grind

theorem idx_sub (r : List K) (n z : Int) (u : Vec K) (x y : Slot K) :
    affine r (fun j => x.d j-y.d j) (x.c-y.c) (x.e-y.e) n z u =
    index r n z u x - index r n z u y := by
  unfold index affine
  rw [dot_fsub]
  grind

structure Near (W : J → List (Slot K)) (r : List K) (N L : Nat) (s : Vec J) (u : Vec K) where
  group : J
  x : Slot K
  y : Slot K
  memx : x ∈ W group
  memy : y ∈ W group
  bound : (index r N (s group) u x-index r N (s group) u y).natAbs ≤ L

variable {r : List K} {N k L : Nat} {s : Vec J} {u : Vec K}
  {W : J → List (Slot K)}

def Narrow (W : J → List (Slot K)) (r : List K) : Prop :=
  ∀ i,∀ x∈W i,∀ y∈W i, (x.e-y.e).natAbs≤1 ∧ ∀ j∈r,(x.d j-y.d j).natAbs≤1

theorem same_rate (W : J → List (Slot K)) (s : Vec J) (u : Vec K)
    (nd : r.Nodup) (len : r.length ≤ k) (sm : Narrow W r)
    (large : (k+1)*(2*L)*size k<N) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤size k ∧ ∃ (t : Vec J) (v : Vec K),
      ∀ i, ∀ x∈W i, ∀ y∈W i,
        (index r N (s i) u x-index r N (s i) u y).natAbs ≤ L →
         index r q (t i) v x=index r q (t i) v y := by
  let d:=fun (j : K) (p : Near W r N L s u) => p.x.d j-p.y.d j
  let c:=fun (p : Near W r N L s u) => p.x.c-p.y.c
  let e:=fun (p : Near W r N L s u) => p.x.e-p.y.e
  let g:=fun (p : Near W r N L s u) => p.group
  have rhs : ∀ p,(affine r (fun j => d j p) (c p) (e p) N (s (g p)) u).natAbs ≤ L := by
    intro p
    unfold d c e g
    rw [idx_sub]
    exact p.bound
  obtain ⟨q,hq,bq,t,v,g0⟩:= allSlopes d c e g s u k N L nd len
    (fun j m p=>(sm _ _ p.memx _ p.memy).2 j m) (fun p=>(sm _ _ p.memx _ p.memy).1)
    rhs large
  refine ⟨q,hq,bq,t,v,?_⟩
  intro i x hx y hy le
  have h:=g0 ⟨i,x,y,hx,hy,le⟩
  dsimp only [d,c,e,g] at h
  rw [idx_sub] at h
  omega

def tw (n : Int) : Rat := (2:Rat)^n

@[simp] theorem tw_zero : tw 0=1 := Rat.zpow_zero _
theorem tw_add (a b : Int) : tw (a+b)=tw a*tw b :=
  Rat.zpow_add (by decide) _ _

theorem tw_ne (a : Int) : tw a≠0 := by
  intro h
  have t:=tw_add a (-a)
  rw [show a + -a=0 by omega,tw_zero,h,Rat.zero_mul] at t
  exact (by decide : (1:Rat)≠0) t

def sigma (s : List I) (w : I → Rat) : Rat := (s.map w).sum

theorem sigma_cons (x : I) (s : List I) (w : I → Rat) :
    sigma (x::s) w=w x+sigma s w := by simp [sigma]

theorem sigma_append (s t : List I) (w : I → Rat) :
    sigma (s++t) w=sigma s w+sigma t w := by simp [sigma]

theorem sigma_map (s : List I) (a : I → J) (b : J → Rat) :
    sigma (s.map a) b = sigma s (fun i => b (a i)) := by simp [sigma,Function.comp_def]

theorem sigma_mul (s : List I) (w : I → Rat) (a : Rat) :
    sigma s (fun i=>a*w i)=a*sigma s w := by
  induction s with
  | nil => simp [sigma]
  | cons x s ih => simp only [sigma_cons,ih,Rat.mul_add]

theorem sigma_congr {s : List I} {v w : I → Rat} (h : ∀ i∈s,v i=w i) : sigma s v=sigma s w :=
  congrArg List.sum (List.map_congr_left h)

theorem has_offset (s : List I) (p : I → Int) : ∃ o : Int, ∀ i∈s, 0≤o+p i := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons t s ih =>
    obtain ⟨o,h⟩:=ih
    refine ⟨max o (-p t),?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have:=h i m;omega

def energy (s : List I) (a p : I → Int) (j : Int) :=
  (s.map fun t=>if p t=j then (a t).natAbs else 0).sum

def evalPow (s : List I) (a p : I→Int) := sigma s (fun i=>(a i : Rat)*tw (p i))

theorem clear {s : List I} (a p : I→Int) {o : Int} (ho : ∀ i∈s,0≤o+p i) :
    ((total s (fun i=>a i*2^(o+p i).toNat) : Int) : Rat) = tw o * evalPow s a p := by
  induction s with
  | nil => simp [total,evalPow,sigma]
  | cons i s ih =>
    simp only [total_cons, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat]
    rw [ih (fun j m => ho j (List.mem_cons_of_mem _ m))]
    rw [← Rat.zpow_natCast,Int.toNat_of_nonneg (ho i List.mem_cons_self)]
    change (a i : Rat)*tw (o+p i)+_ = _
    simp only [evalPow,sigma_cons,tw_add]
    grind only

theorem zero_clear {s : List I} (a p : I→Int) {o : Int} (ho : ∀ i∈s,0≤o+p i) :
    total s (fun i=>a i*2^(o+p i).toNat)=0 ↔ evalPow s a p=0 := by
  rw [←Rat.intCast_inj,clear a p ho,Rat.intCast_ofNat,Rat.mul_eq_zero]
  simp [tw_ne]


theorem dyadic_split {a p rate : I→Int} {s : List I}
    (light : ∀ j,energy s a p j≤2^L)
    (same : ∀ i∈s,∀ j∈s,(p i-p j).natAbs≤L → rate i=rate j)
    (z : evalPow s a p=0) (t : Int) :
    evalPow s (fun i=>if rate i=t then a i else 0) p=0 := by
  obtain ⟨o,ho⟩:=has_offset s p
  let e:=fun i => (o+p i).toNat
  have hm : ∀ j,mass s a e j≤2^L := by
    intro j
    refine Nat.le_trans ?_ (light (j-o))
    have h : mass s a e j=energy s a p (j-o) := by
      unfold mass energy
      refine congrArg List.sum (List.map_congr_left ?_)
      intro i hi
      have:=ho i hi
      have u : e i=j ↔ p i=j-o := by unfold e;omega
      simp only [u]
    exact Nat.le_of_eq h
  have adj : ∀ i∈s,∀ j∈s,e i≤e j+L → e j≤e i+L → rate i=rate j := by
    intro i a j b
    unfold e
    have:=ho i a
    have:=ho j b
    intro h g
    exact same i a j b (by omega)
  have u:=split_sum s a e rate hm adj ((zero_clear a p ho).mpr z) t
  apply (zero_clear _ _ ho).mp
  refine Eq.trans (total_congr ?_) u
  intro i _
  split <;> simp [e]

def packet (s : List I) (a p rate : I→Int) : Poly :=
  s.map (fun i => ⟨(a i:Rat)*tw (p i),rate i⟩)

theorem packet_coeff (s : List I) (a p rate : I→Int) (t : Int) :
    Poly.coeff (packet s a p rate) t =
      evalPow s (fun i=>if rate i=t then a i else 0) p := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    unfold packet at *
    rw [List.map_cons]
    unfold Poly.coeff at *
    rw [Poly.test,ih]
    simp only [evalPow,sigma_cons,Mon.test,Poly.atExp]
    split <;> simp

/-- A simultaneous Laurent lift with no bound on the degrees, number
    of terms, number of equations, or the original shift amounts. -/
theorem lift_slots (W : J → List (Slot K)) (s : Vec J) (u : Vec K)
    (nd : r.Nodup) (len : r.length ≤ k) (sm : Narrow W r)
    (large : (k+1)*(2*L)*size k<N)
    (light : ∀ i j,energy (W i) Slot.a (index r N (s i) u) j ≤ 2^L)
    (eq : ∀ i,evalPow (W i) Slot.a (index r N (s i) u)=0) :
    ∃ q : Int, q≠0 ∧ q.natAbs≤size k ∧ ∃ (t : Vec J) (v : Vec K),
      ∀ i,Poly.Equal (packet (W i) Slot.a (index r N (s i) u) (index r q (t i) v)) [] := by
  obtain ⟨q,hq,bq,t,v,hs⟩:=same_rate W s u nd len sm large
  refine ⟨q,hq,bq,t,v,?_⟩
  intro i z
  rw [packet_coeff]
  exact dyadic_split (light i) (hs i) (eq i) z

#print axioms lift_slots
end Breakpoint
