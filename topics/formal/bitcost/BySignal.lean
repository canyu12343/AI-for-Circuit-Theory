import ByTwin
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {C:Int}

def Signal (a w p:Nat) (C z:Int) (i:Nat) : Prop :=
  InBand a i ∧ (i=p ∨ (2≤p ∧ p<i ∧ ∃x:Int,
    (x=1 ∨ x=z ∨ ∃j,InBand a j ∧ x=M j) ∧
    2^p*x<2^w ∧ (2^(i-p)=C+x ∨ 2^(i-p)=C-x)))

structure Mark (a w p:Nat) (C z:Int) : Prop where
  high:6≤a
  cap:w+2≤2*a
  odd:C%2=1
  base:3≤C
  val:z+1=2^p*C

theorem mod_four (h:2≤i) : (2:Int)^i%4=0:=by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [Int.pow_add]
  change (4*2^u:Int)%4=0
  omega

theorem Mark.large (f:Mark a w p C z) (lo:2≤p) : C<z ∧ z%4=3:=by
  have lift:=Int.mul_le_mul_of_nonneg_right (up lo) (show 0≤C by have:=f.base;omega)
  have:=f.val;have:=f.base
  have tag:Trace z p:=⟨C,f.val⟩
  exact ⟨by omega,(tag.drop lo).mod4⟩

theorem Mark.root_only (f:Mark a w p C z) (wide:a≤p+1)
    (ty:x=1 ∨ x=z ∨ ∃j,InBand a j ∧ x=M j) (cap:2^p*x<2^w) : x=1:=by
  have hi:=f.high
  have top:=f.cap
  have upper:=up (show w≤p+(a-1) by omega)
  rw [Int.pow_add] at upper
  have lt:x<2^(a-1):=by
    by_cases bad:2^(a-1)≤x
    · have:=Int.mul_le_mul_of_nonneg_left bad (Int.le_of_lt (pos p))
      omega
    omega
  rcases ty with e|rfl|⟨j,b,rfl⟩
  · exact e
  · have:=up (show a-1≤p by omega)
    have:=Int.mul_le_mul_of_nonneg_left f.base (Int.le_of_lt (pos p))
    have:=f.val;have:=pos p;omega
  have:=b.1
  have:=Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) (show a-1<j by omega)
  unfold M at lt;omega

theorem Mark.wide (f:Mark a w p C z) (b:a≤p+1) :
    Twin (Signal a w p C z):=by
  by_cases par:p%2=0
  · let P:=fun i:Nat=>p<i ∧ i%2=0 ∧ (2^(i-p)=C+1 ∨ 2^(i-p)=C-1)
    have t:Thin P:=by
      rintro i j ⟨hi,oi,e⟩ ⟨hj,oj,g⟩
      have:=mod_four (show 2≤i-p by omega)
      have:=mod_four (show 2≤j-p by omega)
      have:=inj (i:=i-p) (j:=j-p) (by omega)
      omega
    obtain ⟨q,e⟩:=t.spot
    refine ⟨p,q,?_⟩
    rintro i ⟨h,m|⟨_,l,x,ty,cap,g⟩⟩
    · exact .inl m
    rw [f.root_only b ty cap] at g
    exact .inr (e i ⟨l,h.2.2,g⟩)
  refine (two_spots (fixed p (C+1)) (fixed p (C-1))).subset ?_
  rintro i ⟨h,m|⟨_,l,x,ty,cap,g⟩⟩
  · have:=h.2.2;omega
  rw [f.root_only b ty cap] at g
  exact g.imp (fun v=>⟨l,v⟩) (fun v=>⟨l,v⟩)

theorem Mark.types (f:Mark a w p C z) (small:p+2≤a) (h:Signal a w p C z i) :
    p<i ∧ i%2=0 ∧
    ((C%4=1 ∧ ((2^(i-p)=C-1 ∨ ∃j:Nat,2^(i-p)=(C-1)+2^j) ∨ 2^(i-p)=C+z)) ∨
     (C%4=3 ∧ (2^(i-p)=C+1 ∨ ∃j:Nat,2^(i-p)+2^j=C+1))):=by
  obtain ⟨band,rule⟩:=h
  have:=band.1;have:=band.2.2
  rcases rule with eq|⟨hp,lt,x,ty,_,e⟩
  · omega
  have:=mod_four (show 2≤i-p by omega)
  have:=f.odd
  obtain ⟨up,mz⟩:=f.large hp
  refine ⟨lt,band.2.2,?_⟩
  rcases ty with rfl|rfl|⟨j,hj,rfl⟩
  · rcases e with u|u
    · exact .inr ⟨by omega,.inl u⟩
    exact .inl ⟨by omega,.inl (.inl u)⟩
  · have:=pos (i-p)
    exact .inl ⟨by omega,.inr (by omega)⟩
  have:=hj.1
  have:=mod_four (show 2≤j by omega)
  unfold M at e
  rcases e with u|u
  · exact .inl ⟨by omega,.inl (.inr ⟨j,by omega⟩)⟩
  exact .inr ⟨by omega,.inr ⟨j,by omega⟩⟩

theorem Mark.limit (f:Mark a w p C z) : Twin (Signal a w p C z):=by
  by_cases wide:a≤p+1
  · exact f.wide wide
  have narrow:p+2≤a:=by omega
  by_cases tag:C%4=1
  · refine (two_spots (diff_cases p (show 0<C-1 by have:=f.base;omega))
      (fixed p (C+z))).subset ?_
    intro i m
    obtain ⟨l,v,⟨_,r⟩|⟨j,_⟩⟩:=f.types narrow m
    · exact r.imp (fun e=>⟨l,v,e⟩) (fun e=>⟨l,e⟩)
    omega
  refine (sum_cases (C+1)).pull (p:=p) (fun _ m=>(f.types narrow m).1) ?_
  intro i m
  obtain ⟨_,_,⟨j,_⟩|⟨_,r⟩⟩:=f.types narrow m
  · exact (tag j).elim
  exact r

#print axioms Mark.limit
end WordBits.Frontier
