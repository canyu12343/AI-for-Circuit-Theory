import ByJoin
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {A B:Int} {f:Cell→Int}

def blocks (a k L:Nat) : Nat→Net
  | 0=>[]
  | 1=>block a k
  | H+2=>trim (block (a+2*(k-L)) L)++blocks a (k-L) L (H+1)

theorem need_cut (w H L:Nat) :
    need (w+2*L) (H+1) L=need w H L+(↑(w+2*L:Nat)):=(by
  rw [need_next]
  unfold need
  have eq:((w+2*L:Nat):Int)=(w:Int)+2*L:=by omega
  rw [eq,Int.mul_add,Int.mul_left_comm (H:Int) 2,Int.mul_comm (H:Int) L]
  omega)

theorem Size.tail (h:Size k D (H+2) L) : Size (k-L) D (H+1) L:=by
  obtain ⟨p,q,_,last,full⟩:=h
  rw [show H+2-1=H+1 by omega,Nat.mul_add,Nat.mul_one] at last
  rw [show H+2=H+1+1 by omega,Nat.mul_add,Nat.mul_one] at full
  exact ⟨p,q,by omega,by rw [Nat.add_sub_cancel];omega,by omega⟩

/-- Construct the H blocks from right to left. The low end has
    length k-(H-1)L and every later block has length L. -/
theorem build_blocks (ha:6≤a) (two:2≤n) (hw:w+2=a+2*k) (lim:w≤u)
    (h:Size k D H L) :
    Piece a k n u D (need w H L) (blocks a k L H):=by
  induction H generalizing k w with
  | zero=>have:=h.count;omega
  | succ H ih=>
    have l:=h.length
    cases H with
    | zero=>
      have lo:=h.last;have up:=h.full
      rw [Nat.mul_one] at up
      simp only [Nat.sub_self,Nat.mul_zero] at lo
      have e:need w 1 L=↑(a+2*(k-1):Nat):=by unfold need;simp;omega
      rw [blocks,e]
      exact segment ha two (by omega) (by omega) (by omega)
    | succ H=>
      have f:=h.tail
      have small:=h.last
      rw [show H+1+1-1=H+1 by omega,Nat.mul_add,Nat.mul_one] at small
      have big:=h.step
      have q:=ih (k:=k-L) (w:=w-2*L) (by omega) (by omega) f
      have r:=segment (a:=a+2*(k-L)) (k:=L) (w:=u) (D:=D)
        (by omega) two (by omega) (by omega) (by omega)
      have e:a+2*(k-L)+2*(L-1)=w:=by omega
      rw [e] at r
      have next:=join_block ha two q r
      rw [show k-L+L=k by omega] at next
      have bill:=need_cut (w-2*L) (H+1) L
      rw [show w-2*L+2*L=w by omega] at bill
      rw [blocks,bill]
      exact next

def bundle (w k H L:Nat) (B:Int) : Int := ((k:Int)+1)*B+need w H L

theorem blocks_cost (ha:6≤a) (two:2≤n) (hw:w+2=a+2*k)
    (h:Size k D H L) (p:AddRight n B f) :
    total f (blocks a k L H)=bundle w k H L B:=by
  have b:=build_blocks ha two hw (Nat.le_refl _) h
  rw [equal_tariff p b.left,b.len,b.charge,Int.natCast_succ]
  rfl

#print axioms build_blocks
#print axioms blocks_cost
end WordBits.Frontier
