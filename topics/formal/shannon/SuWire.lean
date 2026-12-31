import SuModel
import SuEntry

/-!
A wire carries the raw target summand as the product of an odd stored
value and a mathematical power of two. Its valuation lies in one of
the named lower digit slots. That index is the certificate needed when
two unrelated classes are joined. A physical gate always consumes the
odd stored values, with only the positive difference of the valuations.
-/
namespace Shift.Positive

theorem odd_part (z : Nat) (h : 0 < z) :
    ∃ p u : Nat, u % 2 = 1 ∧ z = 2^p * u := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases ho : z % 2 = 1
    · exact ⟨0,z,ho,by simp⟩
    obtain ⟨p,u,odd,eq⟩ := ih (z/2) (by omega) (by omega)
    refine ⟨p+1,u,odd,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^p),Nat.mul_assoc,← eq]
    omega

def Wire (b : Nat) (l : List Entry) (a : List Gate) (z : Nat) : Prop :=
  ∃ i ∈ l.map Entry.pos, ∃ p u : Nat,
    b*i ≤ p ∧ p < b*(i+1) ∧ Has a u ∧ z = 2^p*u

theorem Wire.extend {b z : Nat} {l : List Entry} {a c : List Gate}
    (h : Wire b l a z) (e : Extend a c) : Wire b l c z := by
  obtain ⟨i,hi,p,u,hp,hq,hu,eq⟩ := h
  exact ⟨i,hi,p,u,hp,hq,e u hu,eq⟩

theorem Wire.restrict {b z : Nat} {l r : List Entry} {a : List Gate}
    (h : Wire b l a z) (e : l.map Entry.pos ⊆ r.map Entry.pos) : Wire b r a z := by
  obtain ⟨i,hi,p,u,hp,hq,hu,eq⟩ := h
  exact ⟨i,e hi,p,u,hp,hq,hu,eq⟩

theorem Wire.exit {b z : Nat} {l : List Entry} {a : List Gate}
    (h : Wire b l a z) (odd : z % 2 = 1) : Has a z := by
  obtain ⟨_,_,p,u,_,_,hu,eq⟩ := h
  cases p with
  | zero => simpa only [eq,Nat.pow_zero,Nat.one_mul] using hu
  | succ p =>
    rw [Nat.pow_succ,Nat.mul_comm (2^p),Nat.mul_assoc] at eq
    omega

theorem Wire.digit {b cap : Nat} {a : List Gate} {e : Entry}
    (tab : Table cap b a) (h : 0 < e.digit ∧ e.digit < 2^b)
    (lim : Entry.low b e ≤ cap) : Wire b [e] a (Entry.low b e) := by
  obtain ⟨p,u,odd,eq⟩ := odd_part _ h.1
  have up : 0 < u := by omega
  have bound : u ≤ e.digit := by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have lim' : e.digit ≤ cap := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) lim
  have pe : p < b := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ up) (Nat.le_of_eq eq.symm)) h.2
  refine ⟨e.pos,List.mem_cons_self ..,b*e.pos+p,u,by omega,?_,
    tab u odd (by omega) (by omega),?_⟩
  · rw [Nat.mul_succ]
    omega
  · rw [Entry.low,eq,Nat.pow_add,Nat.mul_assoc]

/-- A single strictly shifted gate for two mathematical wires. -/
private theorem put {p q u v x y cap : Nat} {a : List Gate}
    (ok : Legal cap a) (hu : Has a u) (hv : Has a v)
    (ex : x = 2^p*u) (ey : y = 2^q*v) (lt : p < q)
    (lim : x+y ≤ cap) :
    ∃ g, Legal cap (g::a) ∧ Has (g::a) g.val ∧ x+y = 2^p * g.val := by
  let g : Gate := ⟨u,v,q-p⟩
  have pos : 0 < g.shift := Nat.sub_pos_of_lt lt
  have eq : x+y = 2^p * g.val := by
    dsimp only [g,Gate.val]
    rw [ex,ey,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have bd : g.val ≤ cap :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2) (n := p)))
      (Nat.le_trans (Nat.le_of_eq eq.symm) lim)
  exact ⟨g,.step ok hu hv pos bd,Has.head (odd_join _ _ _ hu.1 pos),eq⟩

theorem Wire.add {b x y cap : Nat} {l r : List Entry} {a : List Gate}
    (ok : Legal cap a) (h : Wire b l a x) (k : Wire b r a y)
    (dis : ∀ i ∈ l.map Entry.pos, ∀ j ∈ r.map Entry.pos, i ≠ j)
    (lim : x+y ≤ cap) :
    ∃ g, Legal cap (g::a) ∧ Wire b (l++r) (g::a) (x+y) := by
  obtain ⟨i,hi,p,u,hp,hp',hu,ex⟩ := h
  obtain ⟨j,hj,q,v,hq,hq',hv,ey⟩ := k
  have ne := dis i hi j hj
  by_cases lt : i < j
  · have hlt : p < q := Nat.lt_of_lt_of_le hp' (Nat.le_trans (Nat.mul_le_mul_left b lt) hq)
    obtain ⟨g,hg,hc,eq⟩ := put ok hu hv ex ey hlt lim
    exact ⟨g,hg,i,by rw [List.map_append]; exact List.mem_append_left _ hi,p,g.val,hp,hp',hc,eq⟩
  · have rev : j+1 ≤ i := by omega
    have hlt : q < p := Nat.lt_of_lt_of_le hq' (Nat.le_trans (Nat.mul_le_mul_left b rev) hp)
    rw [Nat.add_comm x y] at lim ⊢
    obtain ⟨g,hg,hc,eq⟩ := put ok hv hu ey ex hlt lim
    exact ⟨g,hg,j,by rw [List.map_append]; exact List.mem_append_right _ hj,q,g.val,hq,hq',hc,eq⟩

theorem Wire.double {b x d cap : Nat} {l : List Entry} {a : List Gate}
    (ok : Legal cap a) (h : Wire b l a x) (hd : 0 < d) (lim : x+2^d*x ≤ cap) :
    ∃ g, Legal cap (g::a) ∧ Wire b l (g::a) (x+2^d*x) := by
  obtain ⟨i,hi,p,u,hp,hp',hu,ex⟩ := h
  have ey : 2^d*x = 2^(d+p)*u := by rw [Nat.pow_add,Nat.mul_assoc,ex]
  obtain ⟨g,hg,hc,eq⟩ := put ok hu hu ex ey (by omega) lim
  exact ⟨g,hg,i,hi,p,g.val,hp,hp',hc,eq⟩

end Shift.Positive
