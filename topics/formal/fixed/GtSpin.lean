import GcLocal
import FuShifts

namespace Fixed.Tri.Sweep
open Ratios Low
open Single (ss)

variable {x n : Nat} {u : Int} {w : Digits} {L : List Nat}

/-- Version of cyclic reduction retaining the target's origin on the
    exponent cycle. The origin is needed to recover the actual shift. -/
theorem spin (b : Bin x u) (large : 40≤x) (far : Far L)
    (small : ∀ i∈L, i+25≤x) (len : L.length=4) (hw : w.length=4)
    (eq : EqM u (ss w) (2^n*binary L)) :
    ∃ k t : Nat, t≤20 ∧ (k+n)%x=t ∧
      (w.map (fun a => (k+a.2)%x)).Perm (L.map (·+t)) := by
  let z := 2*x*(n+1)
  have nz : n≤z := by
    have h := Nat.mul_le_mul_right (n+1) (show 1≤2*x by omega)
    unfold z
    omega
  let v := z-n
  have ve : EqM u (2^v*2^n) 1 := by
    rw [←Int.pow_add,show v+n=z by unfold v;omega]
    unfold z
    rw [Int.pow_mul]
    exact (b.double.powers (n+1)).chain (.ofEq Int.one_pow)
  obtain ⟨t,ht,ct⟩ := clearance large (show w.length≤4 by omega) v
  obtain ⟨a,pa,ea,_⟩ := b.rotate w (v+t)
  have matchEq : EqM u (ss a) (binary (L.map (·+t))) := by
    rw [binary_shift]
    refine ea.rev.chain ((eq.scale _).chain ?_)
    have q := (ve.right (binary L)).scale (2^t)
    rw [Int.pow_add,Int.mul_comm ((2:Int)^v),Int.mul_assoc,←Int.mul_assoc ((2:Int)^v)]
    rwa [Int.one_mul] at q
  have ha : a.length=4 := by simpa only [List.length_map,hw] using congrArg List.length pa
  have za := boundFour ha (x:=x) (by
    intro j m
    obtain ⟨i,e,y⟩ := List.mem_map.mp (pa ▸ List.mem_map_of_mem (f:=Prod.snd) m)
    rw [←y]
    exact ct _ e)
  have zb := boundFour (w:=colored (L.map (·+t))) (by simp [colored,len]) (x:=x) (by
    intro j m
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp e
    have := small q h
    dsimp;omega)
  rw [colored_sum] at zb
  have big := b.noWrap (by omega)
  have e := matchEq.small (by omega) (by omega)
  have go := Single.rigid_two (far.translate t) e (by simp [len,ha])
  refine ⟨v+t,t,ht,?_,?_⟩
  · rw [show v+t+n=t+z by unfold v;omega]
    unfold z
    rw [Nat.mul_comm 2 x,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [←pa]
  simpa [Function.comp_def] using go.map Prod.snd

#print axioms spin
end Fixed.Tri.Sweep
