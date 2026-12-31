import FsBridge
import FmStack

/-! Execute an all-singleton mixed-window block, retaining every
insertion result. No side computation is permitted in a star chain. -/
namespace FanIn.Star
open FanIn.Mixed

def Short (cs : List Group) : Prop := ∀ c∈cs, c.more=[]

def Seen (g S x : Nat) (ys : List Nat) : List Group → Prop
  | [] => True
  | c::cs => Seen g S x ys cs ∧ emitted g S x c cs∈1::ys

variable {g S cut x : Nat} {xs ys : List Nat} {c : Group} {pre cs : List Group}

theorem Seen.keep (h : Seen g S x xs cs) (e : List.IsSuffix xs ys) :
    Seen g S x ys cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨ih h.1,retained e h.2⟩

theorem Seen.label (h : Seen g S x xs (pre++c::cs)) : emitted g S x c cs∈1::xs := by
  induction pre with
  | nil => exact h.2
  | cons _ _ ih => exact ih h.1

theorem execute (hg : 2≤g) (p : Path g xs) (atX : xs.headD 1=x)
    (ord : Ordered S cut cs) (short : Short cs) (taps : ∀ c∈cs, c.first.value∈1::xs) :
    ∃ out, Made g xs out (run g S x cut cs) (S-cut+cs.length) ∧ Seen g S x out cs := by
  induction cs generalizing cut with
  | nil =>
    obtain ⟨out,h⟩ := p.walk hg atX (S-cut)
    exact ⟨out,h,by trivial⟩
  | cons c cs ih =>
    obtain ⟨mid,h,old⟩ := ih ord.2
      (fun _ mem => short _ (List.mem_cons_of_mem _ mem))
      (fun _ mem => taps _ (List.mem_cons_of_mem _ mem))
    obtain ⟨post,f⟩ := h.path.insert hg h.endpt (h.saved (taps _ (List.mem_cons_self ..)))
    rw [←short_input (g:=g) (short c (List.mem_cons_self ..))] at f
    change Made g mid post (emitted g S x c cs) 1 at f
    obtain ⟨out,t⟩ := f.path.walk hg f.endpt (c.pos-cut)
    have low : cut≤c.pos := ord.1
    have high : c.pos≤S := Ordered.bound ord.2
    refine ⟨out,((h.thenDo f).thenDo t).budget ?_,
      old.keep (f.keep.trans t.keep),t.saved f.current⟩
    rw [List.length_cons]
    omega

def Usable (xs : List Nat) (b : Block) : Prop :=
  Ordered b.S 0 b.gs ∧ Short b.gs ∧
    (∀ c∈b.gs, c.first.value∈1::xs) ∧ ∀ y∈b.terms, y∈1::xs

variable {b : Block}

theorem Usable.keep (u : Usable xs b) (e : List.IsSuffix xs ys) : Usable ys b :=
  ⟨u.1,u.2.1,fun _ h => retained e (u.2.2.1 _ h),fun _ h => retained e (u.2.2.2 _ h)⟩

theorem block (hg : 2≤g) (p : Path g xs) (atX : xs.headD 1=x)
    (u : Usable xs b) (valid : ∀ c∈b.gs, c.Valid g) :
    ∃ out, Made g xs out (b.target g x) b.duration ∧ Seen g b.S x out b.gs := by
  obtain ⟨ord,short,taps,terms⟩ := u
  obtain ⟨mid,h,labels⟩ := execute hg p atX ord short taps
  obtain ⟨out,f⟩ := h.path.translate hg h.endpt b.terms
    (fun _ hy => h.saved (terms _ hy))
  rw [block_eq ord valid] at f
  exact ⟨out,h.thenDo f,labels.keep f.keep⟩

end FanIn.Star
