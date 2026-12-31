import BxOneBound

/- Exact cost lower bound for the one-auxiliary case.
   Regular labels use a prefix induction on divisibility of z+1,
   with a reserve for a future over-shifted subtraction.
   The two exceptional auxiliary families are discharged by
   classifying the affected target gates and pricing two outputs. -/
namespace WordBits.One
set_option maxHeartbeats 1500000

theorem delta_sum (n:Nat) (l:Net) :
    total (units n) l=(l.length:Int)*(n+1)+total (delta n) l:=by
  induction l with
  | nil=>simp [total]
  | cons c l ih=>
    rw [total_cons,total_cons,ih,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    unfold delta;omega

theorem lower {a k n w:Nat} {l:Net} (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) (ok:Solves l (targets a k)) (fit:Fits l w)
    (nd:(1::labels l).Nodup) (len:l.length=k+1) :
    ((k:Int)+1)*(n+1)+w≤total (units n) l:=by
  obtain ⟨u,h⟩:=single_aux v ha hn (by omega) ok fit nd len
  rw [delta_sum,len,Int.natCast_succ]
  have:=net_bound v hk hw ok h
  omega

#print axioms lower
end WordBits.One
