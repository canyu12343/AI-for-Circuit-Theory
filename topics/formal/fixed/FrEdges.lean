import FrGroups

namespace Fixed.Four
namespace Book

def Valid (B : Book) (i : Int) : Prop := ∃ c, i ∈ B.words c

variable {B : Book} {l : List Token} {v w : Vertex l} {i j a b : Int} {x y : Token}

theorem Valid.dvd (vi : B.Valid i) : (32768 : Int) ∣ i := by
  obtain ⟨c,h⟩ := vi
  exact B.step c i h

theorem Valid.sep (vi : B.Valid i) (vj : B.Valid j)
    (s : i ≤ j + 5376) (t : j ≤ i + 5376) : i = j := by
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_sub vi.dvd vj.dvd) (by omega)
  omega

/-- Within one offset group a close pair has identical original addresses. -/
theorem same_site (len : l.length ≤ 6) (vx : Own v x) (vy : Own v y)
    (vi : B.Valid i) (vj : B.Valid j)
    (h : near (x.2.atAddr i) (y.2.atAddr j)) : i = j := by
  have q := vx.close vy len
  have r := vy.close vx len
  simp only [near, Term.atAddr] at h
  exact vi.sep vj (by omega) (by omega)

def Touch (B : Book) (v w : Vertex l) (i j : Int) : Prop :=
  v ≠ w ∧ ∃ x y, Own v x ∧ Own w y ∧ i ∈ B.words x.1 ∧ j ∈ B.words y.1 ∧
    near (x.2.atAddr i) (y.2.atAddr j)

theorem Touch.rev (h : B.Touch v w i j) : B.Touch w v j i := by
  obtain ⟨ne,x,y,vx,wy,mi,mj,q⟩ := h
  exact ⟨Ne.symm ne,y,x,wy,vx,mj,mi,q.2,q.1⟩

theorem Touch.valid (h : B.Touch v w i j) : B.Valid i := by
  obtain ⟨_,x,_,_,_,mi,_⟩ := h
  exact ⟨x.1,mi⟩

theorem Touch.ne_addr (h : B.Touch v w i j) : i ≠ j := by
  obtain ⟨ne,x,y,vx,wy,_,_,q⟩ := h
  intro e
  simp only [near, Term.atAddr] at q
  exact ne (vx.link wy (by unfold near; omega))

theorem Touch.unique (h : B.Touch v w i j) (f : B.Touch v w a b)
    (len : l.length ≤ 6) : i = a := by
  have vi := h.valid
  have vj := h.rev.valid
  have va := f.valid
  have vb := f.rev.valid
  have ij := h.ne_addr
  obtain ⟨_,x,y,vx,wy,_,_,d⟩ := h
  obtain ⟨_,u,t,vu,wt,_,_,e⟩ := f
  have d1 := vx.close vu len
  have d2 := vu.close vx len
  have d3 := wy.close wt len
  have d4 := wt.close wy len
  simp only [near,Term.atAddr] at d e
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.dvd_sub (Int.dvd_sub vi.dvd vj.dvd) (Int.dvd_sub va.dvd vb.dvd)) (by omega)
  have p := B.four [i,i,i,b] [i,i,a,j] rfl rfl
    (by simp; exact ⟨vi,vb⟩)
    (by simp; exact ⟨vi,va,vj⟩)
    (by simp; omega)
  have q : i ∈ [a,j] := p.cons_inv.cons_inv.mem_iff.mp List.mem_cons_self
  simpa [ij] using q

def Edge (B : Book) (v w : Vertex l) : Prop := ∃ i j, B.Touch v w i j

theorem Edge.rev (h : B.Edge v w) : B.Edge w v := by
  obtain ⟨i,j,t⟩ := h
  exact ⟨j,i,t.rev⟩

theorem Edge.ne (h : B.Edge v w) : v ≠ w := by
  obtain ⟨_,_,t⟩ := h
  exact t.1

noncomputable def label (B : Book) (v w : Vertex l) : Int := by
  classical
  exact if h : B.Edge v w then Classical.choose h else 0

theorem Touch.label (h : B.Touch v w i j) (len : l.length ≤ 6) : B.label v w = i := by
  have e : B.Edge v w := ⟨i,j,h⟩
  unfold Book.label
  rw [dite_eq_left e]
  obtain ⟨_,g⟩ := Classical.choose_spec e
  exact g.unique h len

theorem Edge.touch (h : B.Edge v w) (len : l.length ≤ 6) :
    B.Touch v w (B.label v w) (B.label w v) := by
  obtain ⟨i,j,g⟩ := h
  rw [g.label len, g.rev.label len]
  exact g

end Book
end Fixed.Four
