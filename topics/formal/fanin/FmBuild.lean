import FmValue

/-! The operations of a mixed block are genuine fan-in-g gates. -/
namespace FanIn.Mixed
open FanIn.Tail
variable {g d n k S cut x : Nat} {net out : Graph} {cs : List Group}

/-- Accurate deadlines for every available power of each inserted label,
ending just before the next insertion, or at cut for the last group. -/
def Harvest (g S x d : Nat) (net : Graph) : Nat → List Group → Prop
  | _, [] => True
  | cut, c::cs =>
      Harvest g S x d net c.pos cs ∧ ∀ v≤c.pos-cut,
        Ready net (d+(S-c.pos)+cs.length+1+v) (g^v*emitted g S x c cs)

theorem Harvest.lift (e : Extends g net out n) (h : Harvest g S x d net cut cs) :
    Harvest g S x d out cut cs := by
  induction cs generalizing cut with
  | nil => trivial
  | cons c cs ih => exact ⟨ih h.1,fun _ hv => e.saved (h.2 _ hv)⟩

/-- Parallel preparation. The sum of the local gate costs is charged.
The additional depth budget k bounds individual sums, not their total. -/
theorem prepare (hg : 2≤g) (circuit : Circuit g net)
    (good : ∀ c∈cs, c.Valid g) (small : ∀ c∈cs, c.steps≤k)
    (inputs : ∀ c∈cs, c.Stored g net d) :
    ∃ out, Extends g net out (sideCount cs) ∧
      ∀ c∈cs, Ready out (d+k) (c.inputs g).sum := by
  induction cs with
  | nil => exact ⟨net,Extends.refl circuit,by simp⟩
  | cons c cs ih =>
    obtain ⟨mid,e,sums⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h))
      (fun _ h => small _ (List.mem_cons_of_mem _ h))
      (fun _ h => inputs _ (List.mem_cons_of_mem _ h))
    have len : (c.inputs g).length=(g-1)*c.steps+1 := by
      simp [Group.inputs,scaled,(good c (List.mem_cons_self ..)).1]
    obtain ⟨out,f,one⟩ := collapse hg e.legal _ len
      (fun _ h => e.saved (inputs c (List.mem_cons_self ..) _ h))
    have cost : sideCount (c::cs)=sideCount cs+c.steps := by
      simp [sideCount,Nat.add_comm]
    refine ⟨out,cost.symm ▸ (e.thenDo f),?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with eq|old
    · subst r
      exact one.later (Nat.add_le_add_left (small _ (List.mem_cons_self ..)) _)
    · exact f.saved (sums _ old)

/-- Evaluate every insertion and full step. The harvested values are
outputs of these very same gates, with no auxiliary copying gates. -/
theorem execute (hg : 2≤g) (circuit : Circuit g net)
    (ord : Ordered S cut cs) (prefixVal : Ready net d x)
    (sums : ∀ c∈cs, Ready net d (c.inputs g).sum) :
    ∃ out, Extends g net out (S-cut+cs.length) ∧
      Ready out (d+(S-cut)+cs.length) (run g S x cut cs) ∧
      Harvest g S x d out cut cs := by
  induction cs generalizing cut with
  | nil =>
    obtain ⟨mid,e,all⟩ := full_steps hg circuit prefixVal (S-cut)
    exact ⟨mid,e,all _ (Nat.le_refl _),by trivial⟩
  | cons c cs ih =>
    obtain ⟨mid,e,r,old⟩ := ih ord.2 (fun _ h => sums _ (List.mem_cons_of_mem _ h))
    have h := e.saved (sums _ (List.mem_cons_self ..))
    obtain ⟨post,f,gate⟩ := insert_gate hg e.legal r (h.later (by omega))
    change Ready post _ (emitted g S x c cs) at gate
    obtain ⟨out,t,all⟩ := full_steps hg f.legal gate (c.pos-cut)
    have left : cut≤c.pos := ord.1
    have right : c.pos≤S := Ordered.bound ord.2
    have cost : S-cut+(c::cs).length=S-c.pos+cs.length+1+(c.pos-cut) := by
      rw [List.length_cons]
      omega
    refine ⟨out,cost.symm ▸ ((e.thenDo f).thenDo t),?_,
      Harvest.lift (f.thenDo t) old,all⟩
    have endp := all _ (Nat.le_refl _)
    rw [show d+(S-c.pos)+cs.length+1+(c.pos-cut)=d+(S-cut)+(c::cs).length by omega] at endp
    exact endp

end FanIn.Mixed
