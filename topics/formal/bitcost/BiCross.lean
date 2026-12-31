import BiCut
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

/-- For disjoint additions, the second parent fixes a residue class.
    Only 56 ordered pairs can have any shortfall. Each is tested against
    the 26 possible shifted inputs of a subtractive read. -/
def shortTest (y z:Int):Bool :=
  if y≠z ∧ slack z<v (y-z) then
    pool.all (fun u=>
      let gap:=(2:Int)^v (y-z)*u+z-y
      decide (gap≤0 ∨ gap%(2^(8+span y))≠0 ∨
        ((y=5 ∨ y=7) ∧ gap%(2^(10+span y))≠0)))
  else true

theorem shortRows : pool.all (fun y=>filter15.all (shortTest y))=true:=by
  decide +kernel

theorem divisible {m:Nat} (eq:h=2^k*x) (a:m≤k) : h%2^m=0:=by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le a
  rw [eq,Int.pow_add,Int.mul_assoc,Int.mul_emod_right]

theorem discount_split (a:y∈pool) (b:e∈pool) (ne:y≠e)
    (hi:8+span y≤k) (od:d%2=1) (eq:2^k*x+y=2^p*d+e) :
    p=v (y-e) ∧ p≤span y+4:=by
  have u:=gap a b ne
  have lo:=v_pair eq
  have ex:=v_strict eq (by omega) (by omega) od
  omega

theorem discount_row (large:8≤b) (shift:b+span y≤(k:Int))
    (hx:x∈pool) (hy:y∈pool) (hz:z∈filter15) (hd:d∈pool) (ne:y≠z)
    (eq:2^k*x+y=2^p*d+z) (loss:slack z<p) :
    p=v (y-z) ∧ (y=5 ∨ y=7) ∧ b≤9:=by
  have u:=discount_split hy (target hz) ne (by omega) (small hd).2.1 eq
  refine ⟨u.1,?_⟩
  have ck:=List.all_eq_true.mp (List.all_eq_true.mp shortRows _ hy) _ hz
  rw [shortTest,ite_eq_left (show y≠z ∧ slack z<v (y-z) by exact ⟨ne,by omega⟩)] at ck
  have r:=of_decide_eq_true (List.all_eq_true.mp ck _ hd)
  rw [←u.1] at r
  have px:0<2^k*x:=Int.mul_pos (pos k) (by have:=(small hx).1;omega)
  have a:2^p*d+z-y=2^k*x:=by omega
  have m:=divisible a (show 8+span y≤k by omega)
  have cond:=(r.resolve_left (by omega)).resolve_left (fun w=>w m)
  exact ⟨cond.1,by
    apply Int.le_of_not_gt
    intro bad
    exact cond.2 (divisible a (by omega))⟩

end LP.Wide
