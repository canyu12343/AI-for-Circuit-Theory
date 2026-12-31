import SevenGridEvaluate
namespace Safe.Seven.Mesh
open Gap Safe.Dual
variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

variable {t:Int}

theorem ts_iff : t∈ts h ↔ -K h≤t ∧ t≤K h := by
  let b:Nat:=2^(6-h)
  have e:(b:Int)=K h:=by simp [b,K]
  change t∈(List.range (2*b+1)).map (fun n:Nat=>(n:Int)-b) ↔ _
  constructor
  · intro hit
    obtain ⟨n,m,eq⟩:=List.mem_map.mp hit
    have := List.mem_range.mp m
    omega
  intro lo
  exact List.mem_map.mpr ⟨(t+b).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem fs_mem (odd:IsOdd f) (bounds:-(2^(h+1))<f ∧ f<2^(h+1)) (ne:f≤-3 ∨ 3≤f) :
    f∈fs h := by
  let b:Nat:=2^(h+1)
  have e:(b:Int)=2^(h+1):=by simp [b]
  obtain ⟨n,k⟩:=odd
  rw [Int.pow_succ] at e bounds
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ne⟩
  change f∈(List.range b).map (fun n:Nat=>1-(b:Int)+2*n)
  exact List.mem_map.mpr ⟨((f+b-1)/2).toNat,List.mem_range.mpr (by omega),by omega⟩

namespace Evidence
variable (z:Frame w M J H a B C d b c η p r s u f h i q τ g)
include z

theorem biasZ (lim:-K h≤t ∧ t≤K h) :
    let n:=(6-h-i)+(8-(w-τ))
    let v:=D h i*(-(η*q))+t
    (-(2^(n+1))<v ∧ v<2^(n+1)) := by
  intro n v
  have hh:=z.hi
  have lt:=z.tw
  have tj:=z.tj
  have : K h<2^n := Int.pow_lt_pow_of_lt (by decide)
    (show 6-h<n by unfold n;omega)
  have dq:=abs_mult z.qAbs (Int.le_of_lt (Safe.Dual.positive _)) z.eqR
  unfold v
  rw [Int.pow_succ]
  rcases z.sign with sg|sg <;> subst η <;>
    simp only [D,Int.neg_one_mul,Int.one_mul,Int.mul_neg,Int.neg_neg] <;> omega

theorem z_eq (lim:-K h≤t ∧ t≤K h) :
    let v:=((ticket w h i τ g q η).z t).eval (X w)
    IsOdd v ∧ ∃k:Nat,D h i*a+t=2^k*v := by
  intro v
  obtain ⟨o,k,e⟩:=carve_ok (positive z) z.og (biasZ z lim)
  refine ⟨o,k,?_⟩
  have a0:=eqA z
  change 2^(8-(w-τ))*g*X w+ -(η*q)=a at a0
  rw [←a0,Int.mul_add]
  rw [Int.pow_add,Int.mul_assoc (2^(6-h-i)) _ g,Int.mul_assoc (2^(6-h-i)) _ (2^(w-8))] at e
  rw [Int.add_assoc]
  exact e

theorem l_eq (hh:h≤4) (t:Int) :
    let v:=((ticket w h i τ g q η).l f t).eval (X w)
    Signed (f-W w h*t) v ∧ 0≤v := by
  intro v
  let raw:Aff:=⟨-(2^(8-(6-h))*t),f⟩
  have lo:-32<raw.bias ∧ raw.bias<32 := by
    have :=z.fAbs
    have :=up (show h+1≤5 by omega)
    change -32<f ∧ f<32
    omega
  have e:raw.eval (X w)=f-W w h*t:=by
    rw [row_scale z];unfold Aff.eval raw;grind
  rw [←e]
  apply unsigned_ok (lower z) lo
  change (16:Int)∣ -(2^(8-(6-h))*t)
  exact Int.dvd_neg.mpr (multiple (show 6-h≤4 by have:=z.hlo;omega) t)

theorem row_eq (hh:h≤4) (sx:Small M x) (sy:Small M y) (old:Row w h i a f x y t) :
    let k:=ticket w h i τ g q η
    (k.z t).eval (X w)=x ∧ (k.l f t).eval (X w)=y := by
  obtain ⟨lo,hi,sg,n,e⟩:=old
  obtain ⟨o,v,eq⟩:=z_eq z ⟨lo,hi⟩
  obtain ⟨sg',py⟩:=l_eq z hh t
  have :=sy.1
  unfold Signed at sg sg'
  exact ⟨Isame o sx.2.2 sx.1 (eq.symm.trans e),by omega⟩

theorem row_present (hh:h≤4) (sx:Small M x) (sy:Small M y) (old:Row w h i a f x y t) :
    ∃p∈(ticket w h i τ g q η).rows f, p.1.eval (X w)=x ∧ p.2.eval (X w)=y := by
  let k:=ticket w h i τ g q η
  have eq:=row_eq z hh sx sy old
  refine ⟨k.row f t,List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨t,ts_iff.mpr ⟨old.1,old.2.1⟩,rfl⟩,?_⟩,eq⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨lt_ok (lower z) (eq.1.symm ▸ (scaled z ▸ sx.2.1 : x<256*X w)),
    lt_ok (lower z) (eq.2.symm ▸ (scaled z ▸ sy.2.1 : y<256*X w))⟩

#print axioms row_present
end Evidence
end Safe.Seven.Mesh
