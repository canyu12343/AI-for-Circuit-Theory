import FgTriangle

namespace Fixed.Low.Guide
open Ratios

variable {N : Net} (P : Guide N) {m i : Nat} {x y : Int}

theorem next (h : N.Run Gate m) (ok : N.Has m) (hi : i<m)
    (e : Direction P.i (P.B i) (N.X i) x) :
    ∃ t, Direction P.i (P.B (i+1)) (N.X (i+1)) t ∧
      (-8910 ≤ t-(2*x+P.W i-P.U i) ∧ t-(2*x+P.W i-P.U i) ≤ 8910) := by
  obtain ⟨_,⟨f,y⟩,⟨g,z⟩,⟨t,r⟩⟩ := P.values h hi
  obtain ⟨ij,ik,jk⟩ := P.order i
  have X := Test.line (h.one _ hi) P.tag (allLast P h ok hi 0)
  have Y := Test.line (h.two _ hi) P.tag (allLast P h ok hi 1)
  have Z := Test.line (h.three _ hi) P.tag (allLast P h ok hi 2)
  have a := triangle ij ik jk X e y (P.there i)
  have b := triangle ij ik jk Y.cycle (P.here i) y z
  have c := triangle ij ik jk Z.flip e r z
  refine ⟨t,by rw [P.side];exact r,?_⟩
  omega

def delta := P.u+P.w-P.v
def alt (i : Nat) : Int := if i%2=0 then 1 else -1
def predict (i : Nat) : Int := ((2:Int)^i-alt i)*P.delta

theorem update (i : Nat) : P.predict (i+1)=
    2*P.predict i+3*(P.U i+P.W i-P.U (i+1)) := by
  unfold predict
  rw [Int.pow_succ,Int.sub_mul,Int.sub_mul,Int.mul_comm ((2:Int)^i),Int.mul_assoc]
  by_cases e : i%2=0
  · have f : (i+1)%2≠0 := by omega
    simp only [alt,U,W,e,f,ite_true,ite_false,Int.neg_mul,Int.one_mul]
    unfold delta
    omega
  · have f : (i+1)%2=0 := by omega
    simp only [alt,U,W,e,f,ite_true,ite_false,Int.neg_mul,Int.one_mul]
    unfold delta
    omega

def margin (i : Nat) : Int := 26730*((2:Int)^i-1)

theorem approx (h : N.Run Gate m) (ok : N.Has m) (i : Nat) (hi : i ≤ m) :
    ∃ e, Direction P.i (P.B i) (N.X i) e ∧
      -margin i ≤ 3*(e-P.U i)-P.predict i ∧
      3*(e-P.U i)-P.predict i ≤ margin i := by
  induction i with
  | zero =>
    refine ⟨_,P.firstX h,?_⟩
    simp [margin,predict,alt]
  | succ i ih =>
    obtain ⟨e,x,w⟩ := ih (by omega)
    obtain ⟨t,d,v⟩ := P.next h ok hi x
    refine ⟨t,d,?_⟩
    rw [P.update]
    unfold margin at *
    rw [Int.pow_succ]
    omega
end Fixed.Low.Guide
