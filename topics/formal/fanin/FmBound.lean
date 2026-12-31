import FmCount

/-! Every proposed pool value is small enough to survive restriction
to the final answer. This includes the harvested positive powers. -/
namespace FanIn.Mixed
variable {g x cut S V seed : Nat} {book : List Entry} {l : Layer} {ls : List Layer}
  {c : Group} {cs : List Group} {b : Block} {after before : List Block}

private theorem times_one {k : Nat} (x : Nat) (h : 0<k) : x≤k*x := by
  have le := Nat.mul_le_mul_right x (show 1≤k from h)
  simpa using le

theorem before_gate (hg : 2≤g) :
    run g S x c.pos cs≤emitted g S x c cs := by
  unfold emitted
  exact Nat.le_trans (times_one _ (by omega : 0<g-1)) (Nat.le_add_right _ _)

theorem before_gap (hg : 2≤g) (hv : V≤c.pos-cut) :
    g^V*emitted g S x c cs≤run g S x cut (c::cs) := by
  have p : 0<g^(c.pos-cut-V) := Nat.pow_pos (by omega)
  have le := times_one (g^V*emitted g S x c cs) p
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel hv] at le
  exact le

theorem before_run (hg : 2≤g) : run g S x c.pos cs≤run g S x cut (c::cs) := by
  have gap : g^0*emitted g S x c cs≤run g S x cut (c::cs) :=
    before_gap hg (Nat.zero_le _)
  rw [Nat.pow_zero,Nat.one_mul] at gap
  exact Nat.le_trans (before_gate hg) gap

theorem run_bound (hg : 2≤g) (pre : List Group) :
    ∃ a, run g S x a cs ≤ run g S x cut (pre++cs) := by
  induction pre generalizing cut with
  | nil => exact ⟨cut,Nat.le_refl _⟩
  | cons t ts ih =>
    obtain ⟨a,le⟩ := ih (cut:=t.pos)
    exact ⟨a,Nat.le_trans le (before_run hg)⟩

theorem blocks_bound (hg : 2≤g) (pre : List Block) :
    target g x after ≤ target g x (pre++after) := by
  induction pre with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.cons_append,target,Block.affine]
    exact Nat.le_trans ih (Nat.le_trans (times_one _ (Block.modulus_pos hg))
      (Nat.le_add_right _ _))

theorem Next.endpoint (hg : 2≤g) (task : Next g book seed ls l) :
    target g (l.initial g) l.blocks=l.answer := by
  obtain ⟨low,high,eq⟩ :=
    borrowing (multiplier_pos (bs:=l.blocks) (r:=l.r) hg) task.high task.eps
  have small := task.budget
  unfold Layer.modulus at small
  have same := (decompose (x:=l.incoming g) hg task.residues
    (Nat.le_trans (by omega) low) high).2
  exact same.trans eq

theorem Next.block_cap (hg : 2≤g) (task : Next g book seed ls l)
    (part : l.blocks=before++b::after) :
    run g b.S (target g (l.initial g) after) 0 b.gs≤l.answer := by
  have mem : b∈l.blocks := by rw [part]; simp
  obtain ⟨_,_,_,place⟩ := task.place b mem
  rw [block_eq (place.grid.order place.dw (Nat.zero_le _))
    (place.grid.valid place.dw place.arity),←task.endpoint hg,part]
  exact Nat.le_trans (Nat.le_add_right _ b.terms.sum)
    (blocks_bound (after:=b::after) hg before)


theorem Next.label_cap (hg : 2≤g) (task : Next g book seed ls l)
    (label : Label g l V x) : g^V*x≤l.answer := by
  cases label with
  | @long before b after d W V pre lower c cs s ts part dw lay group room _ =>
    have cap := task.block_cap hg part
    rw [group] at lay cap
    have fit := lay.suffix.room room
    obtain ⟨cut,le⟩ := run_bound (S:=b.S) (x:=target g (l.initial g) after)
      (cs:=lower::c::cs) (cut:=0) hg pre
    exact Nat.le_trans (before_gap hg fit)
      (Nat.le_trans (before_run hg) (Nat.le_trans le cap))
  | @short before b after d W pre c r cs part _ _ group _ _ =>
    have cap := task.block_cap hg part
    rw [group] at cap
    obtain ⟨cut,le⟩ := run_bound (S:=b.S) (x:=target g (l.initial g) after)
      (cs:=c::r::cs) (cut:=0) hg pre
    exact Nat.le_trans (before_gap hg (Nat.zero_le _)) (Nat.le_trans le cap)

theorem Next.order (task : Next g book seed ls l) : finish seed ls≤l.answer := by
  rw [task.feed,Layer.incoming,Layer.answer]
  have one := task.eps
  have le := Nat.div_le_self l.z (l.modulus g)
  omega

theorem Scheduled.label_cap (hg : 2≤g) (plan : Scheduled g book seed ls)
    (mem : l∈ls) (label : Label g l V x) : g^V*x≤finish seed ls := by
  induction ls with
  | nil => simp at mem
  | cons p ps ih =>
    have task : Next g book seed ps p := plan.2
    rcases List.mem_cons.mp mem with e|old
    · subst p
      exact task.label_cap hg label
    · exact Nat.le_trans (ih plan.1 old) task.order

end FanIn.Mixed
