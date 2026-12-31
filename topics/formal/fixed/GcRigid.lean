import GcWheel
import FgSupport
namespace Fixed.Tri
open Ratios Low
open Single (ss dot)
variable {x n : Nat} {u : Int} {w : Digits} {L : List Nat}

theorem boundFour (hw : w.length=4) (h : ∀ a∈w, a.2+5≤x) :
    -(4*2^(x-5)) ≤ ss w ∧ ss w ≤ 4*2^(x-5) := by
  have hi : ∀ a∈w, a.2≤x-5 := fun a m => Nat.le_sub_of_add_le (h a m)
  have b:= estimate hi
  rw [hw] at b;exact b

theorem Bin.noWrap (b : Bin x u) (e : 5≤x) :
    (8:Int)*2^(x-5)<u := by
  have p := Int.pow_pos (m:=x-5) (by decide : (0:Int)<2)
  have g : (2:Int)^x=2^(x-5)*32 := by
    conv => lhs;arg 2;rw [←Nat.sub_add_cancel e]
    rw [Int.pow_add];rfl
  rcases b with rfl|rfl <;> omega

/-- Reduction modulo a signed binomial, followed by choosing a gap
    in the exponent cycle. No bound on the four input powers. -/
theorem Bin.cyclic (b : Bin x u) (large : 40≤x) (far : Far L)
    (small : ∀ i∈L, i+25≤x) (len : L.length=4) (hw : w.length=4)
    (eq : EqM u (ss w) (2^n*binary L)) :
    ∃ k t : Nat, t≤20 ∧ (w.map (fun a => (k+a.2)%x)).Perm (L.map (·+t)) ∧
      ∀ a∈w,good u x k a := by
  obtain ⟨v,ve⟩ := b.move (by omega) n
  obtain ⟨t,ht,ct⟩ := clearance large (show w.length≤4 by omega) v
  obtain ⟨a,pa,ea,ok⟩ := b.rotate w (v+t)
  have z : EqM u (ss a) (binary (L.map (·+t))) := by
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
  have eq2 := z.small (by omega) (by omega)
  have go := Single.rigid_two (far.translate t) eq2 (by simp [len,ha])
  refine ⟨v+t,t,ht,?_,ok ?_⟩
  · rw [←pa]
    simpa [Function.comp_def] using go.map Prod.snd
  intro j p
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (go.subset p)
  rfl
end Fixed.Tri
