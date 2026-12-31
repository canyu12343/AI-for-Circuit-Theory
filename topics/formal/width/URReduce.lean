import URGates
namespace Safe.UR
open Gap Safe.Dual Safe.Seven
variable {w p r s u n : Nat} {M J H a B C d b c η f q g x y z : Int}

open Safe.Seven.Graph
variable {T l : List Int}

theorem reduce_clean (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (sq:2^w*2^w≤H) (c:Circuit l) (clean:Clean l)
    (out:Outputs T l) (budget:l.length≤T.length+2) (hit:H∈l) (bound:∀x∈l,x≤H) :
    Answer T l.length H ∨ Capped (left w) (·≤right w) l := by
  obtain ⟨r,ord,_⟩:=schedule c clean
  have big:(8:Int)≤2^w:=up (by omega:3≤w)
  have := large_sq big
  have o:Top (1::l) r H:= by
    refine ⟨ord,List.mem_cons_of_mem _ hit,by omega,(c.good _ hit).2,?_⟩
    intro x mx nx
    rcases List.mem_cons.mp mx with e|m
    · subst x;exact ⟨by decide,by omega,one_odd⟩
    have := bound _ m
    exact ⟨(c.good _ m).1,by omega,(c.good _ m).2⟩
  by_cases has:∃y,Must (1::l) r H y
  · obtain ⟨_,m⟩:=has
    obtain ⟨J,f,ge⟩:=frame o rfl big sq m nd no1 fit out budget
    rcases solveNew f hw rfl sq m c clean with ⟨u,v,su,sv,reach⟩|done
    · obtain ⟨s,cs,os,ls,low⟩:=pack (fun _ k=>f.small k) su sv reach
      exact .inl ⟨s,cs,os,by omega,low⟩
    exact .inr done
  exact .inl (none_needed o out (fun x mx=>by have:=fit x mx;omega) (fun x h=>has ⟨x,h⟩))


def Solution (w:Nat) (T:List Int) (H:Int) (n:Nat) :=
    ∃ l,Capped (left w) (·≤right w) l ∧ Outputs T l ∧ (∀x∈l,x≤H) ∧ l.length≤n

theorem reduce (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (sq:2^w*2^w≤H) (c:Circuit l) (out:Outputs T l) (budget:l.length≤T.length+2)
    (bound:∀x∈l,x≤H) :
    Answer T l.length H ∨ Solution w T H l.length := by
  obtain ⟨p,cp,clean,sub,len,all⟩:=prune c
  have op:Outputs T p:=by
    intro x hx
    rcases List.mem_cons.mp (out x hx) with e|m
    · rw [e];exact List.mem_cons_self
    exact all _ m
  have bp : ∀x∈p,x≤H := fun x mx=>bound _ (sub mx)
  by_cases hit:H∈p
  · rcases reduce_clean hw nd no1 fit sq cp clean op (by omega) hit bp with
        ⟨s,cs,os,ls,low⟩|done
    · exact .inl ⟨s,cs,os,by omega,low⟩
    exact .inr ⟨p,done,op,bp,len⟩
  refine .inl ⟨p,cp,op,len,?_⟩
  intro x hx
  have :=bp _ hx
  have ne:x≠H:=fun e=>hit (e ▸ hx)
  omega

theorem smallCap (hw:14≤w) (c:Circuit l) (fit:Fits (right w) l) :
    Capped (left w) (·≤right w) l :=
  (Safe.Dyad.cap (by unfold right;omega) c fit).mono (by unfold right left;omega) (fun _ h=>h)

theorem hold (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (m:Nat) (c:Circuit l) (out:Outputs T l) (budget:l.length≤T.length+2)
    (bound:∀x∈l,x≤m) : Solution w T m l.length := by
  induction m generalizing l with
  | zero =>
    have :=positive (right w)
    exact ⟨l,smallCap hw c (fun _ e=>by have:=bound _ e;omega),
      out,bound,Nat.le_refl _⟩
  | succ m ih =>
    by_cases high : (2:Int)^w*2^w≤↑(m+1)
    · rcases reduce hw nd no1 fit high c out budget bound with ⟨s,cs,os,ls,low⟩|done
      · obtain ⟨p,cp,op,lim,len⟩:=ih cs os (by omega) (fun x mx=>by have:=low x mx;omega)
        exact ⟨p,cp,op,(fun x mx=>by have:=lim x mx;omega),by omega⟩
      exact done
    have h := up (show w+w≤right w by unfold right;omega)
    rw [Int.pow_add] at h
    exact ⟨l,smallCap hw c (fun _ e=>by have:=bound _ e;omega),
      out,bound,Nat.le_refl _⟩

/-- The shift reduction is compatible with every nonnegative numerical cap. -/
theorem preserving (hw:14≤w) (nd:T.Nodup) (no1:1∉T) (fit:Fits w T)
    (budget:n≤T.length+2) (m:Nat) :
    Solution w T m n ↔ ∃l,Circuit l ∧ Outputs T l ∧ (∀x∈l,x≤m) ∧ l.length≤n := by
  constructor
  · rintro ⟨l,c,o,b,k⟩
    exact ⟨l,c.circuit,o,b,k⟩
  rintro ⟨l,c,o,b,k⟩
  obtain ⟨s,cs,os,bs,ls⟩:=hold hw nd no1 fit m c o (by omega) b
  exact ⟨s,cs,os,bs,by omega⟩

#print axioms hold
#print axioms preserving
end Safe.UR
