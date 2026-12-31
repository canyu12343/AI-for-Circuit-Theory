import SqGridClass

namespace Single.Square.Web
open Atom
variable {i j:Nat} {x y z t:Atom}

def raw (W:Web) (w:Nat→Nat) (x:Atom) : Int:=
  Avoid.score (List.range W.s) w (W.coeff x)

theorem raw_slot (W:Web) (w:Nat→Nat) (hi:i<W.s) :
    W.raw w (slot i)=(w i:Int):=Avoid.unit_in List.nodup_range (List.mem_range.mpr hi) w

theorem raw_tip (W:Web) (w:Nat→Nat) (hi:i<W.m) :
    W.raw w (tip i)=(w (W.a i):Int)+w (W.b i)-w (W.c i):=by
  obtain ⟨a,b,c,_⟩:=W.proper i hi
  rw [raw,coeff,Avoid.sub,Avoid.add]
  change W.raw w (slot (W.a i))+W.raw w (slot (W.b i))-W.raw w (slot (W.c i))=_
  rw [W.raw_slot w a,W.raw_slot w b,W.raw_slot w c]

structure Generic (W:Web) (f:Atom→Int) : Prop where
  range : ∀x∈W.atoms,-(W.atoms.length^4:Nat)≤f x ∧ f x≤2*(W.atoms.length^4:Nat)
  sum : ∀i,i<W.m → f (slot (W.a i))+f (slot (W.b i))=f (slot (W.c i))+f (tip i)
  reflect : ∀x∈W.atoms,∀y∈W.atoms,∀z∈W.atoms,∀t∈W.atoms,
    f x+f y=f z+f t → W.Equal x y z t

theorem generic (W:Web) : ∃f:Atom→Int,W.Generic f:=by
  obtain ⟨w,small,stable⟩:=Avoid.sums (List.range W.s) List.nodup_range W.atoms W.coeff
  refine ⟨W.raw w,?_,?_,?_⟩
  · intro x mx
    cases x with
    | slot p=>
      rw [W.raw_slot w (W.slot_mem.mp mx)]
      have:=small p;omega
    | tip i=>
      rw [W.raw_tip w (W.tip_mem.mp mx)]
      have:=small (W.a i);have:=small (W.b i);have:=small (W.c i)
      omega
  · intro i hi
    obtain ⟨a,b,c,_⟩:=W.proper i hi
    rw [W.raw_slot w a,W.raw_slot w b,W.raw_slot w c,W.raw_tip w hi]
    omega
  intro x mx y my z mz t mt eq p hp
  exact stable _ mx _ my _ mz _ mt eq _ (List.mem_range.mpr hp)

structure Code (W:Web) (f:Atom→Nat) : Prop where
  zero : ∃x∈W.atoms,f x=0
  small : ∀x∈W.atoms,f x≤9*W.atoms.length^4
  gap : ∀x∈W.atoms,∀y∈W.atoms,x≠y → f x+2≤f y ∨ f y+2≤f x
  sum : ∀i,i<W.m → f (slot (W.a i))+f (slot (W.b i))=f (slot (W.c i))+f (tip i)
  reflect : ∀x∈W.atoms,∀y∈W.atoms,∀z∈W.atoms,∀t∈W.atoms,
    f x+f y=f z+f t → W.Equal x y z t

variable {W:Web} {f:Atom→Int} {g:Atom→Nat}

theorem Generic.inj (h:W.Generic f) (mx:x∈W.atoms) (my:y∈W.atoms)
    (e:f x=f y) : x=y:=by
  have pair:=h.reflect x mx x mx y my x mx (by omega)
  exact W.distinct mx my (fun i hi=>by have:=pair _ hi;omega)

/-- Translate by the minimum and multiply by three. The original integer
    weights and possible negative fourth points are handled before casting. -/
theorem Generic.code (h:W.Generic f) (pos:0<W.s+W.m) : ∃g:Atom→Nat,W.Code g:=by
  have live:W.atoms.map f≠[]:=by
    intro e
    have:=W.atom_count
    rw [List.map_eq_nil_iff.mp e,List.length_nil] at this
    omega
  let base:=(W.atoms.map f).min live
  have low:∀x∈W.atoms,base≤f x:=fun x mx=>List.min_le_of_mem (List.mem_map.mpr ⟨x,mx,rfl⟩)
  have member:base∈W.atoms.map f:=List.min_mem live
  obtain ⟨u,mu,eu⟩:=List.mem_map.mp member
  let g:=fun x=>3*(f x-base).toNat
  have affine (x:Atom) (mx:x∈W.atoms) : (g x:Int)=3*(f x-base):=by
    have:=low x mx
    unfold g
    omega
  refine ⟨g,⟨u,mu,by unfold g;omega⟩,?_,?_,?_,?_⟩
  · intro x mx
    have:=(h.range _ mu).1
    have:=(h.range _ mx).2
    have:=affine x mx
    omega
  · intro x mx y my ne
    have different:f x≠f y:=fun eq=>ne (h.inj mx my eq)
    have:=affine x mx
    have:=affine y my
    omega
  · intro i hi
    obtain ⟨a,b,c,_⟩:=W.proper i hi
    have:=affine _ (W.slot_mem.mpr a)
    have:=affine _ (W.slot_mem.mpr b)
    have:=affine _ (W.slot_mem.mpr c)
    have:=affine _ (W.tip_mem.mpr hi)
    have:=h.sum _ hi
    omega
  intro x mx y my z mz t mt eq
  apply h.reflect x mx y my z mz t mt
  have:=affine x mx;have:=affine y my
  have:=affine z mz;have:=affine t mt
  omega

theorem Code.inj (h:W.Code g) (mx:x∈W.atoms) (my:y∈W.atoms)
    (eq:g x=g y) : x=y:=by
  apply Classical.byContradiction;intro ne
  have:=h.gap x mx y my ne
  omega

#print axioms generic
#print axioms Generic.code
end Single.Square.Web
