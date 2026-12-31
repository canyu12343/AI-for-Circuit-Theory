import QfLift
import DyadicRun

/- Uniform periodicity for every helper budget, not just four.
   This part compiles arbitrary lifted DAGs back to unrestricted circuits. -/
namespace Breakpoint
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open RootThree
variable {x y z : Poly} {G : Cells} {N N' k M : Nat} {d q : Int}

def specialize (d : Int) (x : Poly) := Poly.test x (fun t => tw (d*t))

def scaleAt (d : Int) (x : Mon) : Rat := x.r * tw (d*x.s)

theorem scaleAt_signed (d : Int) {x : Mon} (h : SignedPower x.r) :
    SignedPower (scaleAt d x) := Dyadic.mul h ⟨_,.inl rfl⟩

theorem specialize_append (d : Int) (x y : Poly) :
    specialize d (x++y)=specialize d x + specialize d y := by
  unfold specialize
  induction x with
  | nil => simp [Poly.test,Rat.zero_add]
  | cons m x ih => simp only [List.cons_append,Poly.test,ih,Rat.add_assoc]

theorem specialize_scale (d : Int) (a : Mon) (x : Poly) :
    specialize d (scaleP a x)=scaleAt d a * specialize d x := by
  unfold specialize scaleP scaleAt
  induction x with
  | nil => simp [Poly.test,Rat.mul_zero]
  | cons m x ih =>
    simp only [List.map_cons,Poly.test,ih,Mon.test,Mon.mul_s,Mon.mul_r,Int.mul_add,tw_add]
    grind only

theorem Formal.specialize_run (f : Formal G) (d : Int) :
    RationalRun (G.map (specialize d)) := by
  induction f with
  | base =>
    have e:specialize d [1]=1 := by simp [specialize,Poly.test,Mon.test,Rat.add_zero]
    rw [List.map_cons,e];exact .base
  | @step l x y z a b _ hx hy ha hb eq _ ih =>
    have e:specialize d z=specialize d (scaleP a x ++ scaleP b y):=eq.testEq _
    rw [List.map_cons,e,specialize_append,specialize_scale,specialize_scale]
    exact .step ih (List.mem_map.mpr ⟨x,hx,rfl⟩) (List.mem_map.mpr ⟨y,hy,rfl⟩)
      (scaleAt_signed d ha) (scaleAt_signed d hb)

theorem specialize_lifted (p : PolyZ) (h : (N':Int)=(N:Int)+d*q) :
    specialize d (lifted p N q) = atN p N' := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [specialize,lifted,packet,List.map_cons,Poly.test,Mon.test,atN,evalPow,sigma_cons] at *
    rw [ih,h,Int.add_mul,Int.mul_assoc d,tw_add,Rat.mul_assoc]

/-- A positive odd, injectively evaluated list, with the input excluded. -/
structure Valid (W : List PolyZ) (N : Nat) (a : PolyZ → Int) : Prop where
  nonemptyRadix : 0<N
  injective : ∀ p∈W,∀ r∈W,a p=a r → p=r
  distinct : (W.map a).Nodup
  positive : ∀ p∈W,1<a p
  odd : ∀ p∈W,Gap.IsOdd (a p)
  value : ∀ p∈W,atN p N=(a p:Rat)

variable {W : List PolyZ} {a b : PolyZ→Int}

theorem Valid.good (h : Valid W N a) : ∀ x∈W.map a, 0<x ∧ Gap.IsOdd x := by
  intro x hx
  obtain ⟨p,m,rfl⟩:=List.mem_map.mp hx
  have:=h.positive _ m
  exact ⟨by omega,h.odd _ m⟩

theorem Valid.lookup (h : Valid W N a) (bound : ∀ p∈W,Height p M) :
    ∃ P, Table P (W.map a) N M ∧ ∀ p∈W,P (a p)=p := by
  classical
  let P := fun x=>if u:x∈W.map a then Classical.choose (List.mem_map.mp u) else []
  have e : ∀ p∈W,P (a p)=p := by
    intro p m
    have hm:a p∈W.map a:=List.mem_map.mpr ⟨_,m,rfl⟩
    unfold P
    simp only [hm,↓reduceDIte]
    obtain ⟨s,t⟩:=Classical.choose_spec (List.mem_map.mp hm)
    exact h.injective _ s _ m t
  refine ⟨P,⟨?_,?_⟩,e⟩
  · intro hx
    obtain ⟨p,m,a1⟩:=List.mem_map.mp hx
    have:=h.positive _ m;omega
  intro x hx
  obtain ⟨p,m,rfl⟩:=List.mem_map.mp hx
  rw [e _ m]
  exact ⟨bound _ m,h.value _ m⟩


def demand (W : List PolyZ) (a : PolyZ→Int) (k : Nat) :=
  FreeCut.Cost (W.map a) (W.length+k)

theorem Valid.program (h : Valid W N a) (bound : ∀ p∈W,Height p M)
    (m : 1≤M) (large : onset k M<N) (c : demand W a k) :
    ∃ q : Int,q≠0 ∧ q.natAbs≤size k ∧ ∃ G : Cells, Formal G ∧ G.length≤W.length+k+1 ∧
      ∀ p∈W,lifted p N q∈G := by
  obtain ⟨P,ht,hl⟩:=h.lookup bound
  obtain ⟨q,qn,bq,G,f,n,outs⟩:=lift_cost (k:=k) (by simpa only [List.length_map,demand] using c)
      h.distinct ht m large
  refine ⟨q,qn,bq,G,f,by simpa using n,?_⟩
  intro p hp
  specialize outs (a p) (List.mem_map.mpr ⟨_,hp,rfl⟩)
  rwa [hl p hp] at outs

/-- No hypothesis on signs or sizes of displacements. -/
theorem Formal.transfer (f : Formal G) (n : G.length≤W.length+k+1)
    (o : ∀ p∈W,lifted p N q∈G) (h' : Valid W N' b)
    (div : q∣(N':Int)-(N:Int)) : demand W b k := by
  obtain ⟨d,hd⟩:=div
  have e : (N':Int)=(N:Int)+d*q:=by rw [Int.mul_comm d];omega
  have r:=f.specialize_run d
  have outputs : ∀ t∈W.map b,(t:Rat)∈G.map (specialize d) := by
    intro t ht
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ht
    exact List.mem_map.mpr ⟨_,o _ hp,(specialize_lifted _ e).trans (h'.value _ hp)⟩
  obtain ⟨l,w,x,y⟩:=r.toCost h'.good outputs
  rw [List.length_map] at y
  exact ⟨l,w,x,by omega⟩

/-- Every sufficiently late feasible instance propagates along a whole
    residue class with small modulus, including earlier valid members. -/
theorem transfer_witness (h : Valid W N a) (bound : ∀ p∈W,Height p M)
    (m : 1≤M) (large : onset k M<N) (c : demand W a k) :
    ∃ u : Nat,0<u ∧ u≤size k ∧ ∀ N' b, Valid W N' b →
      (u:Int)∣(N':Int)-(N:Int) → demand W b k := by
  obtain ⟨q,qn,bq,G,f,n,o⟩:=h.program bound m large c
  exact ⟨q.natAbs,Int.natAbs_pos.mpr qn,bq,fun _ _ h' d =>
    f.transfer n o h' (Int.natAbs_dvd.mp d)⟩

def lc : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (lc n)

def period (k : Nat) := lc (size k)

theorem lc_pos (n : Nat) : 0<lc n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos (by omega : 0<n+1) ih

theorem period_pos (k : Nat) : 0<period k := lc_pos _

theorem lc_cover {u n : Nat} (p : 0<u) (h : u≤n) : u∣lc n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lc]
    by_cases e : u=n+1
    · exact e ▸ Nat.dvd_lcm_left u _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_right _ _)

theorem budget_propagates (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W,Height p M) (m : 1≤M) (large : onset k M<N)
    (shift : (period k:Int)∣(N':Int)-(N:Int)) (c : demand W a k) : demand W b k := by
  obtain ⟨u,p,bq,go⟩:=transfer_witness h bound m large c
  exact go N' b h' (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (lc_cover p bq)) shift)

theorem periodicity (h : Valid W N a) (h' : Valid W N' b)
    (bound : ∀ p∈W,Height p M) (m : 1≤M)
    (large : onset k M<N) (large' : onset k M<N')
    (shift : (period k:Int)∣(N':Int)-(N:Int)) : demand W a k ↔ demand W b k := by
  have rev:(period k:Int)∣(N:Int)-(N':Int):=by
    rw [←Int.neg_sub];exact Int.dvd_neg.mpr shift
  exact ⟨budget_propagates h h' bound m large shift,budget_propagates h' h bound m large' rev⟩

#print axioms transfer_witness
#print axioms period_pos
#print axioms periodicity
end Breakpoint
