import QfLift

/- Reduction of dyadic rational totals in each residue class.
   No homomorphism from all of Rat to a positive characteristic is assumed. -/
namespace FiniteShift
open RootThree Breakpoint
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500

def rem (p : Nat) [NeZero p] (x : Int) : Fin p :=
  ⟨(x%p).toNat, by
    have h : (p:Int) ≠ 0 := by have := NeZero.ne p; omega
    exact (Int.toNat_lt (Int.emod_nonneg _ h)).mpr (by simpa using Int.emod_lt x h)⟩

variable {p : Nat} [NeZero p] {x y : Rat} {a b c : Int}

@[simp] theorem rem_val (n : Int) : ((rem p n).val:Int) = n%p := by
  have h : (p:Int) ≠ 0 := by have := NeZero.ne p; omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ h)

theorem rem_ext (h : a%p=b%p) : rem p a=rem p b := by
  apply Fin.ext
  simp only [rem,h]

@[simp] theorem rem_id (i : Fin p) : rem p i.val=i := by
  have v : (i.val:Int)%p=i.val := Int.emod_eq_of_lt (by omega) (by omega)
  apply Fin.ext
  simp [rem,v]

theorem rem_eq (a b : Int) : rem p a=rem p b ↔ (a-b)%(p:Int)=0 := by
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  refine ⟨fun h=>?_,rem_ext⟩
  rw [← rem_val,← rem_val,h]

theorem rem_add_eq (x y : Int) (i : Fin p) :
    rem p (x+y)=i ↔ rem p y=rem p ((i.val:Int)-(rem p x).val) := by
  rw [rem_val (p:=p)]
  have t : rem p ((i.val:Int)-x%(p:Int))=rem p ((i.val:Int)-x) := by
    apply rem_ext
    rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod]
  rw [t,rem_eq]
  conv => lhs; rhs; rw [← rem_id i]
  rw [rem_eq]
  have h : x+y-(i.val:Int) = y - ((i.val:Int)-x) := by omega
  rw [h]

def Red (x : Rat) (a : Int) : Prop :=
  ∃ n : Nat, ∃ m : Int, x * (((4:Int)^n : Int):Rat) = (m:Rat) ∧ m%3=a%3

theorem pow4_red (n : Nat) : (4:Int)^n%3=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.mul_emod,ih];rfl

theorem Red.cast (a : Int) : Red (a:Rat) a :=
  ⟨0,a,by simp,rfl⟩

theorem Red.change (h : Red x a) (e : a%3=b%3) : Red x b := by
  obtain ⟨n,t,w,r⟩:=h
  exact ⟨n,t,w,r.trans e⟩

theorem Red.reduce (h : Red x a) : Red x (rem 3 a).val :=
  h.change (by rw [rem_val];simp)

theorem Red.neg (h : Red x a) : Red (-x) (-a) := by
  obtain ⟨n,t,w,r⟩:=h
  exact ⟨n,-t,by rw [Rat.neg_mul,w,Rat.intCast_neg],by omega⟩

theorem Red.add (h : Red x a) (g : Red y b) : Red (x+y) (a+b) := by
  obtain ⟨n,t,w,r⟩:=h
  obtain ⟨m,z,u,s⟩:=g
  refine ⟨n+m,t*4^m+z*4^n,?_,?_⟩
  · rw [Int.pow_add,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul]
    rw [←w,←u]
    grind only
  rw [Int.add_emod,Int.mul_emod,Int.mul_emod z,pow4_red,pow4_red,r,s]
  simp

theorem Red.mul (h : Red x a) (g : Red y b) : Red (x*y) (a*b) := by
  obtain ⟨n,t,w,r⟩:=h
  obtain ⟨m,z,u,s⟩:=g
  refine ⟨n+m,t*z,?_,?_⟩
  · rw [Int.pow_add,Rat.intCast_mul,Rat.intCast_mul,←w,←u]
    grind only
  rw [Int.mul_emod,r,s,←Int.mul_emod]

theorem Red.unique (h : Red x a) (g : Red x b) : a%3=b%3 := by
  obtain ⟨n,t,w,r⟩:=h
  obtain ⟨m,z,u,s⟩:=g
  have e : t*4^m=z*4^n := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul,←w,←u]
    grind only
  have f:=congrArg (fun j:Int=>j%3) e
  simp only [Int.mul_emod t,Int.mul_emod z,pow4_red,Int.mul_one,Int.emod_emod,r,s] at f
  exact f

def parity (n : Int) : Int := if n%2=0 then 1 else -1

theorem pow2_red (n : Nat) : (2:Int)^n%3=parity n%3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod,ih]
    unfold parity
    split <;> split <;> omega

theorem pow4_tw (n : Nat) : (((4:Int)^n:Int):Rat)=tw (2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Rat.intCast_mul,ih,
      show (2:Int)*n.succ=2*n+2 by omega,tw_add]
    have a : ((4:Int):Rat)=tw 2 := by decide
    rw [a]

theorem red_tw (n : Int) : Red (tw n) (parity n) := by
  let d:=(-n).toNat
  let z:=(n+2*d).toNat
  have w : (z:Int)=n+2*d := by unfold z d;omega
  refine ⟨d,(2:Int)^z,?_,?_⟩
  · rw [pow4_tw,←tw_add,←w]
    simp [tw,Rat.intCast_pow,Rat.zpow_natCast]
  rw [pow2_red,w]
  have v : (n+2*(d:Int))%2=n%2 := by omega
  simp only [parity,v]

def unit (s : Bool) : Int := if s then -1 else 1

theorem red_signed (h : SignedPower x) : ∃ s : Bool, Red x (unit s) := by
  obtain ⟨n,e⟩:=h
  have u:=red_tw n
  by_cases g:n%2=0
  · rw [parity,ite_eq_left g] at u
    rcases e with rfl|rfl
    · exact ⟨false,u⟩
    exact ⟨true,u.neg⟩
  rw [parity,ite_eq_right g] at u
  rcases e with rfl|rfl
  · exact ⟨true,u⟩
  exact ⟨false,by simpa [unit,tw] using u.neg⟩

#print axioms Red.unique
#print axioms red_signed
end FiniteShift
