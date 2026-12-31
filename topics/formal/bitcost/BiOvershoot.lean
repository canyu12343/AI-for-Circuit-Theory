import BiRules
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

/-- A second small certificate for the range of one charged gate.
    No division by an unbounded quantity is checked by finite search. -/
def residueRow (z e:Int) : Bool :=
  let k:=v (z-e)
  if span z≤k then
    pool.all fun x=>
      let m:=(2:Int)^k*x+e-z
      decide (m≤0 ∨ m%(2^(10+span z))≠0)
  else true

theorem residueRows : filter15.all (fun z=>pool.all fun y=>
    if y=z then true else residueRow z y && residueRow z (-y))=true:=by
  decide +kernel

theorem no_overshoot (mx:x∈pool) (md:d∈pool) (mz:z∈filter15)
    (lim:e≤1197) (val:v (z-e)≤9) (chk:residueRow z e=true)
    (posk:0<k) (eq:2^p*d+z=2^k*x+e) : p≤9+span z:=by
  apply Nat.le_of_not_gt
  intro bad
  have:=v_pair eq
  have pk:k<p:=by omega
  have exactV:=v_strict eq pk (by omega) (small mx).2.1
  have minK:span z≤k:=by
    apply Nat.le_of_not_gt
    intro lt
    have high:=WordBits.up (show k+11≤p by omega)
    rw [Int.pow_add] at high
    have:=Int.mul_le_mul_of_nonneg_left (small md).1 (Int.le_of_lt (pos p))
    have:=Int.mul_le_mul_of_nonneg_left (small mx).2.2.1 (Int.le_of_lt (pos k))
    have:=WordBits.up (show 1≤k by omega)
    have:=(small (target mz)).1
    omega
  rw [residueRow] at chk
  dsimp only at chk
  rw [exactV,ite_eq_left minK] at chk
  have r:=of_decide_eq_true (List.all_eq_true.mp chk _ mx)
  have gap:2^k*x+e-z=2^p*d:=by omega
  have source:=Int.mul_pos (pos p) (show 0<d by have:=(small md).1;omega)
  exact (r.resolve_left (by omega)) (divisible gap (by omega))

theorem read_limit (g:Up a) (t:Read a c) (op:c.op=.minusL) (r:c.r=0) :
    c.p≤9+span c.z:=by
  have ck:=List.all_eq_true.mp (List.all_eq_true.mp residueRows _ t.z) _ g.y
  rw [ite_eq_right (Ne.symm t.ny)] at ck
  have both:=Bool.and_eq_true_iff.mp ck
  have cmp:=pair_check (target t.z) g.y
  rcases t.block with ⟨_,_,_,x,last⟩|⟨_,_,_⟩
  · have eq:= (last.resolve_right (fun e=>by have:=e.1;grind)).2
    rcases g.cases with ⟨_,posE⟩|⟨_,negE⟩
    · exact no_overshoot g.x x t.z (small g.y).2.2.1 (cmp.1 t.ny).1 both.1
        g.p (eq.symm.trans posE)
    have lo: -a.y≤1197:=by have:=(small g.y).1;omega
    exact no_overshoot g.x x t.z lo cmp.2.1 both.2 g.p (by omega)
  omega

#print axioms read_limit
end LP.Wide
