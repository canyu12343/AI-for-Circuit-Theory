import FgCover
import FgDiff

namespace Fixed.Low
open Ratios

structure Entry (i : Axis) (x : Int) extends Tile x where
  spaced : 2 ≤ gap
  inside : Tile.inList toTile (board i)

structure Pin (i : Axis) (x y z d : Int) where
  L : Entry i x
  R : Entry i y
  D : Entry i d
  offL : L.pos ≠ D.pos
  offR : R.pos ≠ D.pos
  matchF : Dyadic z
    (binary [L.pos,L.pos+L.gap] + binary [R.pos,R.pos+R.gap])

variable {x y z d : Int} {i j k c : Axis}

theorem Trace.pin (t : Trace i x y z d) : Nonempty (Pin i x y z d) := by
  obtain ⟨l,hl,pl⟩ := t.L.tile
  obtain ⟨r,hr,pr⟩ := t.R.tile
  obtain ⟨q,hq,pq⟩ := t.D.tile
  have contains {x : Int} (p : Part (board i) x 2) (e : Tile x)
      (h : p.bits.Perm [e.pos,e.pos+e.gap]) : e.inList (board i) :=
    ⟨p.mem (h.symm.subset (by simp)),p.mem (h.symm.subset (by simp))⟩
  refine ⟨⟨⟨l,hl,contains t.L l pl⟩,⟨r,hr,contains t.R r pr⟩,
    ⟨q,hq,contains t.D q pq⟩,?_,?_,?_⟩⟩
  · intro h
    change l.pos=q.pos at h
    apply t.disj l.pos ((Part.inherit t.perm).1 (pl.symm.subset (by simp)))
    rw [h]
    exact pq.symm.subset (by simp)
  · intro h
    change r.pos=q.pos at h
    apply t.disj r.pos ((Part.inherit t.perm).2 (pr.symm.subset (by simp)))
    rw [h]
    exact pq.symm.subset (by simp)
  · have v := t.F.val
    rw [←binary_perm t.perm,binary_append,binary_perm pl,binary_perm pr] at v
    exact v

namespace Entry
theorem same (a : Entry i x) (b : Entry j x) : a.gap=b.gap :=
  Tile.same _ _ a.spaced b.spaced

theorem diff (a : Entry i x) : inDiff i a.gap :=
  a.location a.inside

theorem both (ne : i ≠ j) (a : Entry i x) (b : Entry j x) :
    a.gap=105 ∨ a.gap=small (hue i j) := by
  have h := b.diff
  rw [←a.same b] at h
  exact twoDiff ne a.diff h

theorem tag (ne : i ≠ j) (ni : i ≠ k) (nj : j ≠ k)
    (a : Entry i x) (b : Entry j x) (c : Entry k x) : a.gap=105 := by
  have u : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      small (hue i j) ≠ small (hue i k) := by decide
  have f := u i j k ne ni nj
  have := a.both ne b
  have := a.both ni c
  omega

theorem isLetter (ne : i ≠ j) (a : Entry i x) (b : Entry j x)
    (t : Entry i d) (away : a.pos ≠ t.pos) (tagged : t.gap=105) :
    a.gap=small (hue i j) := by
  rcases a.both ne b with h|h
  · have locked {x : Int} (q : Entry i x) (e : q.gap=105) :
        q.pos = dPlace i :=
      locate_tag _ _ q.inside.1 _ q.inside.2 (by rw [e])
    exact (away ((locked _ h).trans (locked _ tagged).symm)).elim
  · exact h

theorem site (a : Entry i x) (h : a.gap=small c) : a.pos=places i c :=
  locate_digit _ _ _ a.inside.1 _ a.inside.2 (by rw [h])

theorem word (a : Entry i x) : Dyadic x (1+2^a.gap) := by
  have p : binary [a.pos,a.pos+a.gap] = 2^a.pos*(1+2^a.gap) := by
    simp only [binary_cons,binary_nil,Int.pow_add,Int.add_zero,Int.mul_add,Int.mul_one]
  exact a.val.thenEq ⟨Shift.one,⟨true,a.pos⟩,by rw [p,Shift.value_one,Int.one_mul];rfl⟩

end Entry
end Fixed.Low
