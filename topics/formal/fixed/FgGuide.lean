import FgLookup
namespace Fixed.Low
open Ratios

/-- Directed ratio in the ordered basis of the two odd binomials.
    Both signs and a common power on the result are unrestricted. -/
def Direction (i j : Axis) (x e : Int) :=
  ∃ p q r : Shift, (p.n:Int)-q.n=e ∧
    p.weight*unit i+q.weight*unit j=r.weight*x

variable {x y z d a : Int} {i j k : Axis} {N : Net}

theorem Direction.rev (h : Direction i j x a) : Direction j i x (-a) := by
  obtain ⟨p,q,r,e,z⟩ := h
  exact ⟨q,p,r,by omega,by rw [Int.add_comm];exact z⟩

theorem Direction.make (g : Gate x y z) (h : Dyadic x (unit i)) (t : Dyadic y (unit j)) :
    ∃ e, Direction i j z e := by
  obtain ⟨p,q,r,g⟩ := g.transfer h t (Dyadic.same _)
  exact ⟨_,p,q,r,rfl,g⟩

def diff (i j k : Axis) : Int := (places i j:Int)-places i k

theorem Pin.directed (p : Pin i x y z d) (h : p.L.gap=small j) (e : p.R.gap=small k) :
    Direction j k z (diff i j k) := by
  have sum := p.matchF
  have form {x : Int} (a : Entry i x) {c : Axis} (w : a.gap=small c) :
      binary [a.pos,a.pos+a.gap] = (2:Int)^(places i c)*unit c := by
    simp only [a.site w,w,binary_cons,binary_nil,Int.add_zero,Int.pow_add,unit,
      Int.mul_add,Int.mul_one]
  rw [form _ h,form _ e] at sum
  obtain ⟨s,t,r⟩ := sum
  refine ⟨t.times ⟨true,places i j⟩,t.times ⟨true,places i k⟩,s,?_,?_⟩
  · simp only [Shift.n_times,diff];omega
  rw [Shift.act,Shift.act,Int.mul_assoc,Int.mul_assoc,←Int.mul_add,r]
  rfl

structure Guide (N : Net) where
  i : Axis
  j : Axis
  k : Axis
  ij : i≠j
  ik : i≠k
  jk : j≠k
  left : Dyadic (N.leaf 0) (unit i)
  mid : Dyadic (N.leaf 1) (unit j)
  right : Dyadic (N.leaf 2) (unit k)
  tag : Dyadic N.d mark
  u : Int
  v : Int
  w : Int
  smallU : -33000≤u ∧ u≤33000
  smallV : -33000≤v ∧ v≤33000
  loop : u+w-v=32768 ∨ u+w-v= -32768
  first : Direction i j (N.pair 0) u
  second : Direction i k (N.pair 1) v
  third : Direction j k (N.pair 2) w
  noPad : ∀ r t, ¬(N.pad r).Hits (ask t)

theorem dataRule : ∀ i j k, i≠j → i≠k → j≠k →
    let a := hue i j
    let b := hue i k
    let c := hue j k
    let u := diff i a b
    let v := diff j a c
    let w := diff k b c
    a≠b ∧ a≠c ∧ b≠c ∧ (-33000≤u ∧ u≤33000) ∧
    (-33000≤v ∧ v≤33000) ∧ (u+w-v=32768 ∨ u+w-v= -32768) := by decide

theorem restore (left : Pin i (N.leaf 0) (N.leaf 1) (N.pair 0) N.d)
    (mid : Pin j (N.leaf 0) (N.leaf 2) (N.pair 1) N.d)
    (right : Pin k (N.leaf 1) (N.leaf 2) (N.pair 2) N.d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (noPad : ∀ r t, ¬(N.pad r).Hits (ask t)) : Nonempty (Guide N) := by
  obtain ⟨t1,t2,t3,ul,vl,q⟩ := dataRule i j k ij ik jk
  have tag := left.D.tag ij ik jk mid.D right.D
  have tag2 := (mid.D.same left.D).trans tag
  have la := left.L.isLetter ij mid.L left.D left.offL tag
  have lb := left.R.isLetter ik right.L left.D left.offR tag
  have lc := mid.R.isLetter jk right.R mid.D mid.offR tag2
  have ax := left.L.word
  have bx := left.R.word
  have cx := mid.R.word
  have tx := left.D.word
  rw [la] at ax
  rw [lb] at bx
  rw [lc] at cx
  rw [tag] at tx
  exact ⟨⟨_,_,_,t1,t2,t3,ax,bx,cx,tx,_,_,_,ul,vl,q,
    left.directed la lb,mid.directed ((mid.L.same left.L).trans la) lc,
    right.directed ((right.L.same left.R).trans lb) ((right.R.same mid.R).trans lc),noPad⟩⟩

theorem guide {m : Nat} (h : N.Run Gate m) (ok : N.Has m) : Nonempty (Guide N) := by
  obtain ⟨f,inj,p⟩ := h.matchCal ok
  obtain ⟨⟨a⟩,na⟩ := Pad.parts (h.pads 0) h.ab (h.initFew 0) (h.initFew 1) h.dFew (p 0)
  obtain ⟨⟨b⟩,nb⟩ := Pad.parts (h.pads 1) h.ac (h.initFew 0) (h.initFew 2) h.dFew (p 1)
  obtain ⟨⟨c⟩,nc⟩ := Pad.parts (h.pads 2) h.bc (h.initFew 1) (h.initFew 2) h.dFew (p 2)
  obtain ⟨u⟩ := a.pin
  obtain ⟨v⟩ := b.pin
  obtain ⟨w⟩ := c.pin
  refine restore u v w (fun s => absurd (inj s) (by decide))
    (fun s => absurd (inj s) (by decide)) (fun s => absurd (inj s) (by decide)) ?_
  intro r
  rcases tri r with rfl|rfl|rfl <;> assumption

#print axioms guide
end Fixed.Low
