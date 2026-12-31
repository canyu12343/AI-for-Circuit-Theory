import FtRequests

namespace Fixed.Probes
open Four.Power Assignment Ratios
variable {m : Nat}

/-- Only the topology of this one probe is assumed. The candidate secondary
    slot may contain an even or negative integer. -/
theorem force {j : Nat} {x : Int} {n : Nat}
    (h : Gate guardOdd x (request j)) (bx : Budget x n) (capB : n ≤ 26) :
    ∃ s t, x = times s t (name j).value := by
  obtain ⟨a,b,r,eq⟩ := h
  obtain ⟨l,f,p,v,len⟩ := bx
  have pos : ∃ c e : Shift, (2:Int)^r.n * request j = c.weight * guardOdd + e.weight*x := by
    by_cases u : r.sign=true
    · exact ⟨a,b,by rw [eq];simp [Shift.weight,u]⟩
    · refine ⟨a.neg,b.neg,?_⟩
      rw [Shift.changeSign,Shift.changeSign,Int.neg_mul,Int.neg_mul,←Int.neg_add,eq]
      simp [Shift.weight,u,Int.neg_mul]
  obtain ⟨c,e,g⟩ := pos
  rw [Budget.act,Budget.act, request, Int.mul_add, ←Int.mul_assoc, ←Int.pow_add] at g
  have h0 := (name j).force (V:=x) (fv:=f) p v (by omega)
      (u:=r.n) (a:=r.n+gap j) g
  exact ⟨_,h0.2.2⟩

theorem necessary {j i : Assignment.Slot m} {x : Int}
    (h : Gate guardOdd x (request j.val)) (bx : Budget x (cap i)) :
    need j ≤ cap i := by
  obtain ⟨s,t,eq⟩ := force h bx (by unfold cap;grind)
  rw [eq] at bx
  rw [←sizes,←Label.length]
  exact bx.scaledWeight (name j.val).ordered (by rw [Label.length,sizes];unfold need;grind)

/-- The rest of an arbitrary circuit may be replaced here by a much larger
    set, namely all integers of signed weight at most 26. -/
abbrev Point (m : Nat) := Option (Assignment.Slot m) ⊕ {v : Int // Budget v 26}

def lookup (p : Int) (r : Assignment.Slot m → Int) : Point m → Int
  | .inl none => p
  | .inl (some i) => r i
  | .inr x => x.val

def leaves : Point m → Nat
  | .inl none => 32
  | .inl (some _) => 64
  | .inr _ => 26

def Seen (p : Int) (r : Assignment.Slot m → Int) (v : Int) :=
  ∃ j, lookup p r j = v

structure Observed (m : Nat) where
  p : Int
  inspected : Assignment.Slot m → Int
  probe : Assignment.Slot m → Int
  small : Budget p 32
  bounded : ∀ i, Budget (inspected i) (cap i)
  gate : ∀ i, Gate p (inspected i) (probe i)
  rootHit : Seen p probe guardOdd
  hit : ∀ i : Assignment.Slot m, Seen p probe (request i.val)

end Fixed.Probes
