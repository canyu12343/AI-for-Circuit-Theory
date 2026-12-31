import PeakScaled
namespace Safe.Peak
open Gap Safe.Dual Safe.Seven

variable {w p r s u h i j τ : Nat} {M J H a B C d b c η x y f g q : Int}

open Safe.Seven.Mesh

def ts : List Int := [-4,-3,-2,-1,0,1,2,3]
def entry (f : Int) (t : Int) : Aff × Aff :=
  if t=-4 then (⟨0,31⟩,⟨128,f⟩) else
  if t=-3 then (⟨124,1⟩,⟨96,f⟩) else
  if t=-2 then (⟨62,1⟩,⟨64,f⟩) else
  if t=-1 then (⟨124,3⟩,⟨32,f⟩) else
  if t=0 then (⟨31,1⟩,⟨0,-f⟩) else
  if t=1 then (⟨124,5⟩,⟨32,-f⟩) else
  if t=2 then (⟨62,3⟩,⟨64,-f⟩) else
  (⟨124,7⟩,⟨96,-f⟩)

def panel (f : Int) : Grid :=
  ⟨⟨31,1⟩,⟨128,f⟩,⟨-128-4*f,-f⟩,⟨124,35⟩,ts.map (entry f)⟩

def Nine : List Int := [-63,-61,-59,-57,-55,-53,-51,-49,-47]

theorem in_nine (lo : -64<f) (hi : f≤ -47) (odd : IsOdd f) : f∈Nine := by
  obtain ⟨v,h⟩ := odd
  simp [Nine]
  omega

theorem row_spec (hw : 14≤w) (ra : a=31*2^(w-7)+1) (lo : -64<f) (hi : f≤ -47)
    (t : Int) (ht : t∈ts) :
    let p := entry f t
    let Z := p.1.eval (2^(w-7))
    let L := p.2.eval (2^(w-7))
    Row w 5 0 a f Z L t ∧ IsOdd Z ∧ 0<L := by
  have z := up (show 7≤w-7 by omega)
  have wh : W w 5=32*2^(w-7) := (pow_prod (m:=5) (by omega : 5+(w-7)=w-(7-5))).symm
  have even := pair_half (show 1≤w-7 by omega)
  dsimp only
  unfold Row
  rw [wh,show D 5 0=4 by decide,show K 5=4 by decide]
  simp [ts] at ht
  rcases ht with e|e|e|e|e|e|e|e <;> subst t
  · rw [show entry f (-4)=(⟨0,31⟩,⟨128,f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inl (by omega),w-5,?_⟩,⟨15,?_⟩,by omega⟩
    · rw [show (2:Int)^(w-5)=4*2^(w-7) from (pow_prod (m:=2) (by omega)).symm];omega
    · omega
  · rw [show entry f (-3)=(⟨124,1⟩,⟨96,f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inl (by omega),0,?_⟩,⟨(124*2^(w-7)+1)/2,?_⟩,by omega⟩
    · omega
    · omega
  · rw [show entry f (-2)=(⟨62,1⟩,⟨64,f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inl (by omega),1,?_⟩,⟨(62*2^(w-7)+1)/2,?_⟩,by omega⟩
    · omega
    · omega
  · rw [show entry f (-1)=(⟨124,3⟩,⟨32,f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inl (by omega),0,?_⟩,⟨(124*2^(w-7)+3)/2,?_⟩,by omega⟩
    · omega
    · omega
  · rw [show entry f (0)=(⟨31,1⟩,⟨0,-f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inr (by omega),2,?_⟩,⟨(31*2^(w-7)+1)/2,?_⟩,by omega⟩
    · omega
    · omega
  · rw [show entry f (1)=(⟨124,5⟩,⟨32,-f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inr (by omega),0,?_⟩,⟨(124*2^(w-7)+5)/2,?_⟩,by omega⟩
    · omega
    · omega
  · rw [show entry f (2)=(⟨62,3⟩,⟨64,-f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inr (by omega),1,?_⟩,⟨(62*2^(w-7)+3)/2,?_⟩,by omega⟩
    · omega
    · omega
  · rw [show entry f (3)=(⟨124,7⟩,⟨96,-f⟩) from rfl]
    simp only [Aff.eval]
    refine ⟨⟨by omega,by omega,.inr (by omega),0,?_⟩,⟨(124*2^(w-7)+7)/2,?_⟩,by omega⟩
    · omega
    · omega

theorem same_row {x y Z L t : Int} (sx : Small M x) (sy : Small M y)
    (r : Row w 5 0 a f x y t) (other : Row w 5 0 a f Z L t) (oz : IsOdd Z) (pl : 0<L) :
    Z=x ∧ L=y := by
  obtain ⟨_,_,sl,n,en⟩ := r
  obtain ⟨_,_,sr,m,em⟩ := other
  exact ⟨Isame oz sx.2.2 sx.1 (em.symm.trans en),unique_pos_sign pl sy.1 sr sl⟩

#print axioms row_spec
end Safe.Peak
