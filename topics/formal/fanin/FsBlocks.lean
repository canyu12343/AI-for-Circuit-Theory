import FsRun

namespace FanIn.Star
open FanIn.Mixed

def Display (g x : Nat) (ys : List Nat) : List Block → Prop
  | [] => True
  | b::bs => Display g x ys bs ∧ Seen g b.S (target g x bs) ys b.gs

def Data (g : Nat) (xs : List Nat) (bs : List Block) : Prop :=
  ∀ b∈bs, Usable xs b ∧ ∀ c∈b.gs, c.Valid g

variable {g x : Nat} {xs ys : List Nat} {b : Block} {before bs : List Block}

theorem Display.keep (h : Display g x xs bs) (e : List.IsSuffix xs ys) :
    Display g x ys bs := by
  induction bs with
  | nil => trivial
  | cons b bs ih => exact ⟨ih h.1,Seen.keep h.2 e⟩

theorem Display.block (h : Display g x xs (before++b::bs)) :
    Seen g b.S (target g x bs) xs b.gs := by
  induction before with
  | nil => exact h.2
  | cons _ _ ih => exact ih h.1

theorem Data.keep (h : Data g xs bs) (e : List.IsSuffix xs ys) : Data g ys bs :=
  fun _ m => ⟨(h _ m).1.keep e,(h _ m).2⟩

/-- A whole segment on one star chain, preserving every insertion
and using the actual positive representatives of all translations. -/
theorem segment (hg : 2≤g) (p : Path g xs) (atX : xs.headD 1=x)
    (data : Data g xs bs) :
    ∃ out, Made g xs out (target g x bs) (duration bs) ∧ Display g x out bs := by
  induction bs with
  | nil => exact ⟨xs,.same p atX _,by trivial⟩
  | cons b bs ih =>
    obtain ⟨mid,h,old⟩ := ih (fun _ m => data _ (List.mem_cons_of_mem _ m))
    obtain ⟨u,valid⟩ := data b (List.mem_cons_self ..)
    obtain ⟨out,f,labels⟩ := block hg h.path h.endpt (u.keep h.keep) valid
    refine ⟨out,(h.thenDo f).budget ?_,old.keep f.keep,labels⟩
    simp [duration,Nat.add_comm]

def credit (l : Layer) := 2*l.r+1+duration l.blocks
def credits (ls : List Layer) := (ls.map credit).sum

variable {l : Layer} {ls : List Layer} {initial : Nat} {book : List Entry}

/-- A level with an incoming quotient and the global positive-contribution
budget of FmStage. The initial prefix and all blocks are star steps. -/
theorem layer (hg : 2≤g) (p : Path g xs) (start : xs.headD 1=l.incoming g)
    (task : Next g book initial ls l) (data : Data g xs l.blocks) :
    ∃ out, Made g xs out l.answer (credit l) ∧ Display g (l.initial g) out l.blocks := by
  obtain ⟨lower,upper,eq⟩ :=
    borrowing (multiplier_pos (bs:=l.blocks) (r:=l.r) hg) task.high task.eps
  have cap := task.budget
  unfold Layer.modulus at cap
  obtain ⟨bound,val⟩ := decompose (x:=l.incoming g) hg task.residues
    (Nat.le_trans (by omega) lower) upper
  obtain ⟨mid,h⟩ := p.high hg start bound
  obtain ⟨out,f,d⟩ := segment hg h.path h.endpt (data.keep h.keep)
  have z := val.trans eq
  unfold startValue at z
  rw [z] at f
  exact ⟨out,h.thenDo f,d⟩

end FanIn.Star
