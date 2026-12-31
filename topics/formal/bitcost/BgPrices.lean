import BgReport

namespace LP
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {n:Nat} {b x:Int} {c:Cell} {q:Bool}

theorem msb_base (h:Good 11 x) : msb 8 x=8+width x.toNat:=by
  have p:=h.1
  have e:(M 8*x).toNat=255*x.toNat:=by
    rw [show M 8=255 by decide];omega
  have t:7≤(255*x.toNat).log2:=(Nat.le_log2 (by omega)).mpr (by omega)
  rw [msb,e,width];omega

theorem msb_step (h:Good 11 x) (a:8≤n) : msb n x+1≤msb (n+1) x:=by
  have p:=h.1
  have v:=Int.mul_pos (show 0<M n by have:=large (show 2≤n by omega);omega)
      (show 0<x by omega)
  have t:M (n+1)*x=2*(M n*x)+x:=by rw [M,M,Int.pow_succ];grind
  have e:=Nat.log2_self_le (n:=(M n*x).toNat) (by omega)
  have r:((M n*x).toNat).log2+1≤((M (n+1)*x).toNat).log2:=by
    apply (Nat.le_log2 (by omega)).mpr
    rw [Nat.pow_succ];omega
  rw [msb,msb]
  omega

theorem scaled (h:Good 11 x) (a:8≤n) : n+width x.toNat≤msb n x:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le a
  clear a
  induction j with
  | zero=>exact Nat.le_of_eq (msb_base h).symm
  | succ j ih=>
    have:=msb_step h (show 8≤8+j by omega)
    rw [←Nat.add_assoc]
    omega

def cutless (n:Nat) (b:Int) (c:Cell) :=
  b+(msb n c.z:Int)-n-normalGain c-carry n c

theorem cutless_le (s:Clean c) (a:8≤n) (b:Int) :
    floorCost b c≤cutless n b c:=by
  have x:=scaled s.left a
  have y:=scaled s.right a
  have z:=scaled s.out a
  rw [floorCost,cutless,debit,reduced]
  dsimp only
  rw [carry8,carry]
  split <;> split <;>omega

theorem as_cutless (h:c.op≠.plus ∨ c.p≤msb n c.y) (b:Int) :
    tariff n b c=cutless n b c:=by
  have e:gain n c=normalGain c:=by
    cases op:c.op
    · have le:=h.resolve_left (by simp [op])
      simp [gain,normalGain,op,le]
    · simp [gain,normalGain,op]
    simp [gain,normalGain,op]
  rw [tariff,delta,units,baseCost,e,cutless]
  omega

theorem fair_ordinary (s:Clean c) (h:dropped q c=true) (b:Int) :
    b-3≤floorCost b c:=by
  have w:∀z∈subgroup q,8≤width z ∧ (q=true→9≤width z):=by
    cases q <;> decide +kernel
  obtain ⟨lo,hi⟩:=w _ (dropped_iff.mp h).1
  have cap:normalGain c≤10:=by
    have p:=s.p
    by_cases e:c.p≤10
    · unfold normalGain;split <;>omega
    have p11:c.p=11:=by omega
    have r:c.r=0:=(s.ok.1.resolve_right (by intro f;omega)).2
    have u:=s.ok.2.2.2
    rw [p11,r,Int.pow_zero,Int.one_mul] at u
    have y:=s.right.1;have yy:=s.right.2.2
    have z:=s.out.1;have zz:=s.out.2.2
    have x:=s.left.1
    cases op:c.op <;> simp only [op,Op.apply] at u <;> first | omega | simp [normalGain,op]
  have f:carry8 c≤1:=s.rep.flag
  simp only [floorCost,debit,reduced]
  omega

def disjointRow (n p:Nat) (x y:Int) :=
  let c:Cell:=⟨x,y,p,0,.plus,2^p*x+y⟩
  c.z<2048→msb n y≤p→
    carry n c=0 ∧ dropped false c=true ∧
    (9≤n ∨ msb n y<p→dropped true c=true) ∧
    (msb n y<p→n≤9)

instance (n p:Nat) (x y:Int) : Decidable (disjointRow n p x y):=by
  unfold disjointRow;dsimp only;infer_instance

theorem disjoint_cases :
    ∀n∈[8,9,10],∀p∈[8,9,10],∀x∈([1,3,5,7]:List Int),∀y∈([1,3]:List Int),
      disjointRow n p x y:=by decide +kernel

theorem disjoint_price (s:Clean c) (a:8≤n) (add:c.op=.plus) (p:msb n c.y≤c.p) :
    n≤10 ∧ carry n c=0 ∧ dropped false c=true ∧
    (9≤n ∨ msb n c.y<c.p→dropped true c=true) ∧ (msb n c.y<c.p→n≤9):=by
  have y:=s.right.1;have yo:=s.right.2.1
  have x:=s.left.1;have xo:=s.left.2.1
  have z:=s.out.2.2
  have base:=scaled s.right a
  have p8:8≤c.p:=by omega
  have r:c.r=0:=(s.ok.1.resolve_right (by intro q;omega)).2
  have e:=s.ok.2.2.2
  rw [add,Op.apply,r,Int.pow_zero,Int.one_mul] at e
  have mx:=Int.mul_le_mul_of_nonneg_left x (Int.le_of_lt (pos c.p))
  have p10:c.p≤10:=by
    by_cases h:11≤c.p
    · have:=up h;omega
    omega
  have u:=Int.mul_le_mul_of_nonneg_right (up p8) (show 0≤c.x by omega)
  have yc:c.y≤3:=by
    by_cases g:5≤c.y
    · have w:3≤width c.y.toNat:=by
        have t:10≤(255*c.y.toNat).log2:=(Nat.le_log2 (by omega)).mpr (by omega)
        rw [width];omega
      omega
    omega
  have ni:n∈[8,9,10]:=by simp;omega
  have pi:c.p∈[8,9,10]:=by simp;omega
  have xi:c.x∈([1,3,5,7]:List Int):=by simp;omega
  have yi:c.y∈([1,3]:List Int):=by simp;omega
  have row:=disjoint_cases n ni c.p pi c.x xi c.y yi
  unfold disjointRow at row
  dsimp only at row
  have eq:(⟨c.x,c.y,c.p,0,.plus,2^c.p*c.x+c.y⟩:Cell)=c:=by
    rw [←r,←add,e]
  rw [eq] at row
  exact ⟨by omega,row (by omega) p⟩

end LP
