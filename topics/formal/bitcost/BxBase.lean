import BcRatio
namespace WordBits
set_option maxHeartbeats 1400000
def span (x:Int):Nat:=if x=1 then 0 else x.toNat.log2+1
def delta (n:Nat) (c:Cell):Int:=units n c-((n:Int)+1)
def Good (w:Nat) (x:Int):=1≤x ∧ x%2=1 ∧ x<2^w

structure Proper (n w:Nat) (c:Cell):Prop where
  hn:w≤n
  two:2≤n
  left:Good w c.x
  right:Good w c.y
  out:Good w c.z
  ok:c.ok
  p:c.p≤w

variable {n w:Nat} {l:Net} {c:Cell} {x:Int}

theorem Legal.good (cl:Legal l) (fit:Fits l w) (mem:x∈labels l) : Good w x:=by
  induction cl with
  | base=>exact (List.not_mem_nil mem).elim
  | @step d q _ _ _ ok ih=>
    rcases List.mem_cons.mp mem with e|u
    · change x=d.z at e
      rw [e]
      exact ⟨ok.2.1,ok.2.2.1,(fit d List.mem_cons_self).1⟩
    exact ih fit.tail u

theorem Legal.rooted (hw:1≤w) (cl:Legal l) (fit:Fits l w) (mem:x∈1::labels l) : Good w x:=by
  rcases List.mem_cons.mp mem with rfl|mem
  · exact ⟨by decide,by decide,by have:=up hw;omega⟩
  exact cl.good fit mem

theorem Legal.proper (two:2≤n) (hn:w≤n) (cl:Legal l) (fit:Fits l w)
    (mem:c∈l) : Proper n w c:=by
  induction cl with
  | base=>exact (List.not_mem_nil mem).elim
  | @step d q old hx hy ok ih=>
    rcases List.mem_cons.mp mem with rfl|m
    · have info:=fit c List.mem_cons_self
      have hw:1≤w:=by
        by_cases e:w=0
        · have f:=info.1
          rw [e] at f
          have:=ok.2.1;omega
        omega
      exact ⟨hn,two,old.rooted hw fit.tail hx,old.rooted hw fit.tail hy,
        ⟨ok.2.1,ok.2.2.1,info.1⟩,ok,info.2.1⟩
    exact ih fit.tail m

#print axioms Legal.proper
end WordBits
