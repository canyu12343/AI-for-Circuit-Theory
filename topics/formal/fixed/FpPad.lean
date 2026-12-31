import FpBase

set_option exponentiation.threshold 65536
namespace Fixed.Low.Emit
open Ratios Probes Build

theorem filled {cap : Int} {d : Nat} {t : Probes.Tree} (m : Made cap d t)
    (n : t.leaves = 2^d) : Full RealGate d t := by
  induction m with
  | @leaf h _ =>
    change 1=2^h at n
    cases h with
    | zero => trivial
    | succ h => rw [Nat.pow_succ] at n; omega
  | @fork h l r z _ _ half op _ ih jh =>
    change l.leaves+r.leaves=2^(h+1) at n
    rw [Nat.pow_succ] at n
    exact ⟨ih (by omega),jh (by omega),op⟩

def Safe (v : Int) := Odd v ∧ Fits 40000 v

theorem subTree {l : List Nat} {d : Nat} (len : l.length=2^d)
    (fit : Fits 40000 (binary l)) (u : Rep (binary l)) :
    ∃ t : Probes.Tree, Full RealGate d t ∧ t.value=u.value ∧
      ∀ v, t.uses v → Safe v := by
  have pos := Nat.two_pow_pos d
  have make : TreeBelow (binary l) l.length d u.value :=
    TreeBelow.build u (by omega) (by omega) (Int.le_refl _)
  obtain ⟨t,m,n,val⟩ := Made.pack make
  refine ⟨t,filled m (n.trans len),val,fun v e => ?_⟩
  obtain ⟨o,h⟩ := m.bounded e
  exact ⟨o,fit.shrink (Int.le_of_lt o.pos) h⟩

def two (j : Axis) := (padBits j).take 2
def oct (j : Axis) := (padBits j).drop 2
def theta (j : Axis) : Nat := if j=0 then 231 else if j=1 then 275 else 239
def ds (j : Axis) : Int := 2^theta j * mark
def mid (j : Axis) := ds j + binary (two j)
def pre (j : Axis) := pair j + mid j

theorem tlen : ∀ j, (two j).length=2^1 := all3 rfl rfl rfl
theorem olen : ∀ j, (oct j).length=2^3 := all3 rfl rfl rfl

theorem two_fit : ∀ j, Fits 40000 (binary (two j)) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)
theorem oct_fit : ∀ j, Fits 40000 (binary (oct j)) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)
theorem mid_fit : ∀ j, Fits 40000 (mid j) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)
theorem pre_fit : ∀ j, Fits 40000 (pre j) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)
theorem target_fit : ∀ j, Fits 40000 (calTarget j) := by
  unfold Fits
  exact all3 (by decide) (by decide) (by decide)
theorem target_odd : ∀ j, Odd (calTarget j) :=
  all3 (as_odd (by decide) (by decide)) (as_odd (by decide) (by decide))
    (as_odd (by decide) (by decide))
theorem finish : ∀ j, pre j+binary (oct j) = calTarget j :=
  all3 (by decide) (by decide) (by decide)

theorem pad (j : Axis) : ∃ p : Pad,
    p.Ready RealGate (pair j) mark ∧ p.out=calTarget j ∧
    ∀ v, p.Hits v → Safe v := by
  have pl : 0<binary (two j) := binary_pos (by rw [tlen];decide)
  have pr : 0<binary (oct j) := binary_pos (by rw [olen];decide)
  have pd : 0<ds j := Int.mul_pos (Int.pow_pos (by decide)) mark_odd.pos
  have pm : 0<mid j := Int.add_pos pd pl
  have pp : 0<pre j := Int.add_pos (pair_odd j).pos pm
  let u := Rep.normalize _ (Int.ne_of_gt pl)
  let v := Rep.normalize _ (Int.ne_of_gt pr)
  let d : Rep (ds j) := ⟨mark,mark_odd,⟨true,theta j⟩,rfl⟩
  let p := Rep.normalize _ (Int.ne_of_gt pm)
  let q := Rep.normalize _ (Int.ne_of_gt pp)
  obtain ⟨a,ha,ea,ba⟩ := subTree (tlen j) (two_fit j) u
  obtain ⟨b,hb,eb,bb⟩ := subTree (olen j) (oct_fit j) v
  have g : Gate (pre j) (binary (oct j)) (calTarget j) :=
    ⟨Shift.one,Shift.one,Shift.one,by simpa using finish j⟩
  have gm : RealGate mark a.value p.value := by rw [ea]; exact d.add u p
  have gl : RealGate (pair j) p.value q.value := (Rep.plain (pair_odd _)).add p q
  have go : RealGate q.value b.value (calTarget j) := by
    rw [eb]
    exact q.gate v (Rep.plain (target_odd j)) g
  refine ⟨⟨a,b,p.value,q.value,calTarget j⟩,⟨ha,hb,gm,gl,go⟩,rfl,fun x h => ?_⟩
  rcases h with h|h|rfl|rfl|rfl
  · exact ba _ h
  · exact bb _ h
  · exact ⟨p.odd,(mid_fit j).of_rep p⟩
  · exact ⟨q.odd,(pre_fit j).of_rep q⟩
  exact ⟨target_odd j,target_fit j⟩

#print axioms pad
end Fixed.Low.Emit
