import Blocks
/- Arbitrary signed exponents, arbitrary initial order. A zero relation among
dyadic terms is represented by clearing a common power of two. -/
namespace Safe.Block

variable {α : Type}

def clearance (p : α → Int) (l : List α) (k : Int) := ∀ x ∈ l, 0 ≤ p x+k

theorem clearable (p : α → Int) (l : List α) : ∃ k, clearance p l k := by
  induction l with
  | nil => exact ⟨0, by simp [clearance]⟩
  | cons x l ih =>
    obtain ⟨k,c⟩ := ih
    refine ⟨max k (-(p x)), List.forall_mem_cons.mpr ⟨by omega,?_⟩⟩
    intro y hy
    have := c y hy
    omega

def tally (c p : α → Int) (k : Int) : List α → Int
  | [] => 0
  | x::xs => c x * 2^((p x+k).toNat) + tally c p k xs

def Zero (c p : α → Int) (l : List α) :=
  ∃ k, clearance p l k ∧ tally c p k l=0

def Close (D : Nat) (p q : α → Int) (l : List α) :=
  ∀ x∈l, ∀ y∈l, -(D:Int)≤p y-p x → p y-p x≤D → q y-q x=p y-p x

theorem tally_perm {l t : List α} (perm : l.Perm t) (c p : α → Int) (k : Int) :
    tally c p k l=tally c p k t := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp [tally,ih]
  | swap => simp only [tally];omega
  | trans _ _ ih il => exact ih.trans il

def pack (c p q : α → Int) (i j : Int) (x : α) : Atom :=
  ⟨c x, (p x + i).toNat, (q x + j).toNat⟩

theorem packed (c p q : α → Int) (i j : Int) (l : List α) :
    eval Atom.old (l.map (pack c p q i j)) = tally c p i l ∧
    eval Atom.fresh (l.map (pack c p q i j)) = tally c q j l := by
  induction l with
  | nil => simp [eval,tally]
  | cons x l ih =>
    rw [List.map_cons,eval,eval,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem localize {l : List α} {D : Nat} {p q : α → Int} {i j : Int}
    (co : clearance p l i) (cn : clearance q l j) (ok : Close D p q l)
    (ord : l.Pairwise (fun a b => p a ≤ p b)) (c : α → Int) :
    Local D (l.map (pack c p q i j)) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    cases l with
    | nil => exact .one _
    | cons y l =>
      obtain ⟨ox,oy⟩ := List.forall_mem_cons.mp co
      obtain ⟨nx,ny⟩ := List.forall_mem_cons.mp cn
      obtain ⟨less,tail⟩ := List.pairwise_cons.mp ord
      have le := less y List.mem_cons_self
      have oy' := oy y List.mem_cons_self
      have ny' := ny y List.mem_cons_self
      have near := ok x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self)
      have rest : Close D p q (y::l) :=
        fun a ha b hb => ok a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      refine .more ?_ ?_ (ih oy ny rest tail)
      · simp only [pack];omega
      · simp only [pack]
        intro small
        have := near (by omega) (by omega)
        omega

/-- All old differences of magnitude at most D retained, no control
on the order of larger differences. All exponents may be negative. -/
theorem preserveZ {l : List α} {w h : Nat} {c p q : α → Int}
    (hc : ∀ x∈l, -(2:Int)^w < c x ∧ c x < 2^w)
    (len : l.length≤2^(h+1)+1) (z : Zero c p l) (ok : Close (w+h) p q l) :
    Zero c q l := by
  obtain ⟨i,co,orig⟩ := z
  obtain ⟨j,cn⟩ := clearable q l
  let cmp := fun x y => decide (p x ≤ p y)
  let t := l.mergeSort cmp
  have perm : t.Perm l := List.mergeSort_perm l cmp
  have ord : t.Pairwise (fun x y => p x ≤ p y) := by
    have tr : ∀ x y z, cmp x y → cmp y z → cmp x z := by simp [cmp];intros;omega
    have tot : ∀ x y, cmp x y || cmp y x := by simp [cmp];intros;omega
    simpa [cmp,t] using List.pairwise_mergeSort tr tot l
  have co' : clearance p t i := fun x hx => co x (perm.mem_iff.mp hx)
  have cn' : clearance q t j := fun x hx => cn x (perm.mem_iff.mp hx)
  have ok' : Close (w+h) p q t :=
    fun x hx y hy => ok x (perm.mem_iff.mp hx) y (perm.mem_iff.mp hy)
  have good := localize co' cn' ok' ord c
  obtain ⟨eo,en⟩ := packed c p q i j t
  have bounded : Bounded w (t.map (pack c p q i j)) := by
    intro a ha
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp ha
    rw [←eq]
    exact hc x (perm.mem_iff.mp hx)
  have final := preserve good bounded (by rw [List.length_map,perm.length_eq];exact len)
    (eo.trans ((tally_perm perm c p i).trans orig))
  exact ⟨j,cn,(tally_perm perm c q j).symm.trans (en.symm.trans final)⟩

#print axioms preserveZ
end Safe.Block
