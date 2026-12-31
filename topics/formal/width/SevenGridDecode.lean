import SevenGridIndexes
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}


theorem digit {m s n t:Nat} (hm:m<s) (ht:t<n) :
    ∃v:Nat, v<s*n ∧ v/n=m ∧ v%n=t := by
  refine ⟨n*m+t,?_,?_,?_⟩
  · have e:=Nat.mul_le_mul_right n (show m+1≤s by omega)
    rw [Nat.succ_mul,Nat.mul_comm m n] at e
    omega
  · rw [Nat.mul_add_div (by omega:0<n),Nat.div_eq_of_lt ht,Nat.add_zero]
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ht]

theorem unpack_mem (lo:2≤h) (gb:3≤g) (gt:g<2^h) (og:IsOdd g)
    (bounds: -(2^i)≤q ∧ q≤2^i) (oq:IsOdd q) (sig:η=1 ∨ η= -1)
    (jlo:1≤j) (jhi:j+i≤7) :
    ∃n,n<size h i ∧ unpack h i n=⟨h,i,j,g,q,η⟩ := by
  have eg:(2:Int)^h=2*((gSize h:Int)+1) := by
    have h0 : 1≤(2:Nat)^(h-1):=Nat.one_le_pow _ _ (by decide)
    have e0:gSize h+1=2^(h-1):=by unfold gSize;omega
    rw [←Int.natCast_add_one,e0,Int.natCast_pow]
    exact pair_half (by omega)
  have eq:(qSize i:Int)=(2:Int)^(max 1 i):=by simp [qSize]
  have ev:(qSize i:Int)=2*2^(max 1 i-1):=eq.trans (pair_half (by omega))
  have lim: (2:Int)^i≤qSize i:=by rw [eq];exact up (by omega)
  obtain ⟨_,_⟩:=og
  obtain ⟨_,_⟩:=oq
  let kg:=((g-3)/2).toNat
  let kq:=((q+(qSize i:Int)-1)/2).toNat
  have lg:kg<gSize h:=by unfold kg;omega
  have lq:kq<qSize i:=by unfold kq;omega
  have eg0:3+2*(kg:Int)=g:=by unfold kg;omega
  have eq0:1-(qSize i:Int)+2*(kq:Int)=q:=by unfold kq;omega
  obtain ⟨ke,le,e0⟩:(∃k:Nat,k<2 ∧ (if k=0 then (-1:Int) else 1)=η) := by
    rcases sig with e|e
    · exact ⟨1,by decide,e.symm⟩
    exact ⟨0,by decide,e.symm⟩
  obtain ⟨ng,mg,dg,rg⟩:=digit (show j-1<7-i by omega) lg
  obtain ⟨nq,mq,dq,rq⟩:=digit mg lq
  obtain ⟨n,m,dn,rn⟩:=digit mq le
  refine ⟨n,m,?_⟩
  unfold unpack
  simp only [dn,dq,dg,rn,rg,rq,eg0,eq0,e0,show j-1+1=j by omega]

theorem lookup (lo:2≤h) (hi:h≤4) (sum:h+i≤6) (gb:3≤g) (gt:g<2^h) (og:IsOdd g)
    (bounds: -(2^i)≤q ∧ q≤2^i) (oq:IsOdd q) (sig:η=1 ∨ η= -1)
    (jlo:1≤j) (jhi:j+i≤7) :
    ∃n,n<count ∧ key n=⟨h,i,j,g,q,η⟩ := by
  obtain ⟨b,lim,ok⟩:=decoder lo hi sum
  obtain ⟨n,lt,yes⟩:=unpack_mem lo gb gt og bounds oq sig jlo jhi
  exact ⟨b+n,by omega,(ok n lt).trans yes⟩

#print axioms lookup
end Safe.Seven.Mesh
