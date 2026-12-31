import SqPackTile
namespace Single.Square.Web

variable {W : Web} {t : List Nat} {F : Nat → List Nat} {ids vs : List Nat}
  {items : List Item} {x y z : Item} {v : Nat}

def Independent (W : Web) (vs : List Nat) : Prop :=
  (∀ v ∈ vs, v < W.m) ∧ vs.Pairwise (fun a b => a ≠ b ∧ ¬ W.Adj a b)

def Legal (t : List Nat) (x : Item) :=
  x.2.Nodup ∧ 2 ≤ x.2.length ∧ x.2 ⊆ t

structure Inventory (t ids : List Nat) (items : List Item) : Prop where
  charge : ∀ x ∈ items, x.1 ∈ ids
  good : ∀ x ∈ items, Legal t x
  disjoint : items.Pairwise Away
  same : ∀ x ∈ items, ∀ y ∈ items, x.1 = y.1 → Related x.2 y.2

/-- Each independent vertex consumes four distinct bottom leaves. -/
def Paid (F : Nat → List Nat) (items : List Item) (vs : List Nat) :=
  ∀ v ∈ vs, ∀ u ∈ F v, ∃ z ∈ items, z.2.length = 2 ∧ u ∈ z.2

theorem Paid.up {l : List Item} (h : Paid F items vs) (sub : items ⊆ l) :
    Paid F l vs := by
  intro v m u k
  obtain ⟨z,e,p⟩ := h v m u k
  exact ⟨z,sub e,p⟩

theorem Inventory.perm {l : List Item} (h : Inventory t ids items)
    (p : items.Perm l) : Inventory t ids l :=
  ⟨fun x m => h.charge x (p.symm.subset m), fun x m => h.good x (p.symm.subset m),
   h.disjoint.perm p reverse, fun x m y n => h.same x (p.symm.subset m) y (p.symm.subset n)⟩

theorem Inventory.rest {l : List Item} (h : Inventory t ids items)
    (s : l.Sublist items) {a : Nat} (ne : ∀ z ∈ l, z.1 ≠ a) :
    Inventory t (ids.erase a) l :=
  ⟨fun x m => (List.mem_erase_of_ne (ne x m)).mpr (h.charge x (s.subset m)),
   fun x m => h.good x (s.subset m), h.disjoint.sublist s,
   fun x m y n => h.same x (s.subset m) y (s.subset n)⟩

theorem Inventory.twin (R : W.Realized t F) (h : Inventory t ids (x::y::items))
    (e : x.1=y.1) : ∃ v, Twin W F x.2 y.2 v := by
  have m : x∈x::y::items := List.mem_cons_self
  have k : y∈x::y::items := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨nx,lo,sx⟩ := h.good _ m
  obtain ⟨ny,_,sy⟩ := h.good _ k
  have p := h.same _ m _ k e
  exact R.twin sx sy nx ny lo ((List.pairwise_cons.mp h.disjoint).1 y List.mem_cons_self p.len) p

theorem Inventory.only_two (R : W.Realized t F) (h : Inventory t ids (x::y::items))
    (e : x.1=y.1) : ∀ z ∈ items, z.1 ≠ x.1 := by
  intro z hz ez
  have m : x∈x::y::items := List.mem_cons_self
  have k : y∈x::y::items := List.mem_cons_of_mem _ List.mem_cons_self
  have j : z∈y::items := List.mem_cons_of_mem _ hz
  have u : z∈x::y::items := List.mem_cons_of_mem _ j
  obtain ⟨nx,lo,sx⟩ := h.good _ m
  obtain ⟨ny,_,sy⟩ := h.good _ k
  obtain ⟨nz,_,sz⟩ := h.good _ u
  obtain ⟨ax,l⟩ := List.pairwise_cons.mp h.disjoint
  have ay := (List.pairwise_cons.mp l).1
  have p := h.same _ m _ k e
  have q := h.same _ m _ u ez.symm
  exact R.no_three sx sy sz nx lo ny nz (ax _ List.mem_cons_self p.len) (ax _ j q.len)
    (ay _ hz (p.len.symm.trans q.len)) p q

theorem Inventory.pack (R : W.Realized t F) (h : Inventory t ids (x::y::items))
    (p : Twin W F x.2 y.2 v) (ind : W.Independent vs) (pay : Paid F items vs) :
    W.Independent (v::vs) ∧ Paid F (x::y::items) (v::vs) := by
  have far : ∀ w ∈ vs, Apart (F v) (F w) := by
    intro w m i a b
    obtain ⟨z,mz,len,inZ⟩ := pay w m i b
    obtain ⟨ax,l⟩ := List.pairwise_cons.mp h.disjoint
    have ay := (List.pairwise_cons.mp l).1
    rcases List.mem_append.mp (p.fills a) with g|g
    · exact ax z (List.mem_cons_of_mem _ mz) (p.left.trans len.symm) i g inZ
    exact ay z mz (p.right.trans len.symm) i g inZ
  refine ⟨⟨List.forall_mem_cons.mpr ⟨p.range,ind.1⟩,
    List.pairwise_cons.mpr ⟨?_,ind.2⟩⟩,?_⟩
  · intro w m
    have ne : v≠w := by
      rintro rfl
      obtain ⟨a,_,_,_,eq,_⟩ := R.block v p.range
      have ma : a∈F v := by rw [eq];simp
      exact far v m a ma ma
    exact ⟨ne,fun adj => by
      obtain ⟨i,b,c⟩ := (R.overlap v p.range w (ind.1 w m) ne).mp adj
      exact far w m i b c⟩
  · intro w m i a
    rcases List.mem_cons.mp m with rfl | m
    · rcases List.mem_append.mp (p.fills a) with g|g
      · exact ⟨x,List.mem_cons_self,p.left,g⟩
      · exact ⟨y,List.mem_cons_of_mem _ List.mem_cons_self,p.right,g⟩
    obtain ⟨z,k,e⟩ := pay w m i a
    exact ⟨z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k),e⟩

#print axioms Inventory.only_two
#print axioms Inventory.pack
end Single.Square.Web
