import ByPathExtract
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

/-- First position in every group of L consecutive sites along each
    residue class of the stride d. Positions run from the high end. -/
def slot (d L r:Nat):Nat := r%d+d*(L*(r/d))

def site (w d L r:Nat):Nat := w - 2*slot d L r

theorem slot_small (low:r<d) (L:Nat) : slot d L r=r:=by
  simp [slot,Nat.mod_eq_of_lt low,Nat.div_eq_of_lt low]

theorem slot_le (d r:Nat) (hL:1≤L) : slot d L r≤L*r:=by
  have e:=Nat.mod_add_div r d
  have f:=Nat.mul_le_mul_right (r%d) hL
  have t:L*(r%d+d*(r/d))=L*r:=congrArg (L*·) e
  rw [Nat.mul_add,Nat.mul_left_comm L d] at t
  unfold slot
  omega

theorem site_target (v:Valid a k) (hw:w+2=a+2*k) (pick:slot d L r<k) :
    InBand a (site w d L r) ∧ M (site w d L r)∈targets a k:=by
  have val:site w d L r=a+2*(k-1-slot d L r):=by unfold site;omega
  rw [val]
  have t:=index_mem (a:=a) (i:=k-1-slot d L r) (k:=k) (by omega)
  obtain ⟨i,h,e⟩:=v.band t
  exact ⟨(M_inj e).symm ▸ h,t⟩

theorem mod_slot (d L r:Nat) : slot d L r%d=r%d:=by
  rw [slot,Nat.add_mul_mod_self_left,Nat.mod_mod]

theorem link_between (h1:Gap (2*d) i m q) (h2:Gap (2*d) j m p)
    (x:w=i+2*u) (y:w=j+2*r) : u%d=r%d ∧
    u≤r+d*q+d*p ∧ r≤u+d*q+d*p:=by
  unfold Gap at h1 h2
  rw [Nat.mul_assoc] at h1 h2
  refine ⟨?_,by omega,by omega⟩
  rcases h1 with a|a <;> rcases h2 with b|b
  · have e:u+d*q=r+d*p:=by omega
    rw [←Nat.add_mul_mod_self_left u d q,e,Nat.add_mul_mod_self_left]
  · have e:u+d*q+d*p=r:=by omega
    rw [←e,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  · have e:r+d*q+d*p=u:=by omega
    rw [←e,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  have e:u+d*p=r+d*q:=by omega
  rw [←Nat.add_mul_mod_self_left u d p,e,Nat.add_mul_mod_self_left]

theorem slot_separated (low:r<u) (con:r%d=u%d) :
    slot d L r+d*L≤slot d L u:=by
  have a:=Nat.mod_add_div r d
  have b:=Nat.mod_add_div u d
  have lt:r/d<u/d:=by
    by_cases bad:u/d≤r/d
    · have:=Nat.mul_le_mul_left d bad;omega
    omega
  have x:=Nat.mul_le_mul_left (d*L) (show r/d+1≤u/d by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc] at x
  unfold slot
  omega

theorem zone_disjoint (hd:1≤d) (hL:L+1=2*D) (low:r<u)
    (s1:2*slot d L r≤w) (s2:2*slot d L u≤w)
    (p1:Zone (2*d) D (site w d L r) c) (p2:Zone (2*d) D (site w d L u) c) :
    False:=by
  obtain ⟨q,hq,x⟩:=p1
  obtain ⟨p,hp,y⟩:=p2
  obtain ⟨m,_,lim⟩:=link_between (u:=slot d L r) (r:=slot d L u) (w:=w) x y
    (by unfold site;omega) (by unfold site;omega)
  rw [mod_slot,mod_slot] at m
  have:=slot_separated (L:=L) low m
  have sm:=Nat.mul_le_mul_left d (show q+p+1≤L by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at sm
  omega

#print axioms zone_disjoint
end WordBits.Frontier
