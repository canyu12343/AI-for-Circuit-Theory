import McFree

/- Two direct constructions for seven polynomial targets. -/
namespace ParitySeven
open Gap FreeCut
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 1800000

variable {N t : Nat} {x y : Int}


def C1 (x : Int) := 1+x^15
def C2 (x : Int) := 1+x^14*C1 x
def C (x : Int) := C2 x+x^2
def D1 (x : Int) := 1+x^4
def D2 (x : Int) := D1 x+x^2
def D (x : Int) := D2 x+x^12
def T (x : Int) := C x ^ 2 - x^27*(D x ^ 2)
def bank (x : Int) : V := [D x,D2 x,D1 x,C x,C2 x,C1 x]
def targets (x : Int) := T x::bank x

def P (x : Int) := x^27*D x-C x
def Q (x : Int) := P x+x^2*P x
def R (x : Int) := Q x+x^31*D x
def S (x : Int) := R x+x^39*D x
def V1 (x : Int) := x^29*C x-S x
def six (x : Int) := T x::V1 x::S x::R x::Q x::P x::bank x

def H (y : Int) := C (y^2)-y^27*D (y^2)
def A (y : Int) := H y+y^23*H y
def B (y : Int) := H y+y^4*A y
def F (y : Int) := A y+y^3*B y
def five (y : Int) := T (y^2)::F y::B y::A y::H y::bank (y^2)

theorem cSeries (x : Int) : C x=1+x^2+x^14+x^29 := by
  unfold C C2 C1
  grind

theorem dSeries (x : Int) : D x=1+x^2+x^4+x^12 := by
  unfold D D2 D1
  omega

theorem fourfold (x : Int) : S x=x^27*(D x ^2)-(1+x^2)*C x := by
  unfold S R Q P
  rw [dSeries]
  grind

theorem sixEq (x : Int) : T x=x^14*C x+V1 x := by
  unfold V1 T
  rw [fourfold,cSeries]
  grind

theorem fiveEq (y : Int) : T (y^2)=y^28*F y+B y := by
  unfold T F B A H
  rw [cSeries,dSeries]
  grind

end ParitySeven
