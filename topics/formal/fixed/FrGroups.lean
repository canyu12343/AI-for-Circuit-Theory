import FrBasis
import FrContacts

/-! Groups of offsets linked by gaps at most 896. Quotients retain multiplicity
in the list of tokens but make only one vertex per connected component. -/
namespace Fixed.Four

variable {l : List Token} {x y z : Token}

inductive Reach (l : List Token) (x : Token) : Token → Prop where
  | refl : Reach l x x
  | step {y z : Token} : Reach l x y → y ∈ l → z ∈ l → near y.2 z.2 → Reach l x z

theorem Reach.trans (h : Reach l x y) (g : Reach l y z) : Reach l x z := by
  induction g with
  | refl => exact h
  | step _ i j a ih => exact .step ih i j a

theorem Reach.rev (h : Reach l x y) : Reach l y x := by
  induction h with
  | refl => exact .refl
  | step _ i j a ih => exact Reach.trans (.step .refl j i ⟨a.2,a.1⟩) ih

private theorem Reach.chain (h : Reach l x y) (hx : x ∈ l) :
    ∃ s : List Token, s ⊆ l ∧ s.Nodup ∧ y ∈ s ∧
      ∀ z ∈ s, z.2.exp ≤ x.2.exp + (s.length : Int) * 896 - 896 := by
  induction h with
  | refl =>
    refine ⟨[x],by simpa,by simp,by simp,?_⟩
    simp
  | @step y z _ _ hz nz ih =>
    obtain ⟨s,sub,nd,ys,prev⟩ := ih
    by_cases mem : z ∈ s
    · exact ⟨s,sub,nd,mem,prev⟩
    refine ⟨z::s,List.cons_subset.mpr ⟨hz,sub⟩,
      List.nodup_cons.mpr ⟨mem,nd⟩,List.mem_cons_self,?_⟩
    intro t mt
    have u := prev y ys
    have v := nz.2
    simp only [List.length_cons]
    rcases List.mem_cons.mp mt with rfl | h
    · omega
    · have w := prev t h
      omega

theorem Reach.bound (h : Reach l x y) (hx : x ∈ l) (len : l.length ≤ 6) :
    y.2.exp ≤ x.2.exp + 4480 := by
  obtain ⟨s,sub,nd,ys,prev⟩ := h.chain hx
  have := prev y ys
  have := nd.length_le_of_subset sub
  omega

def connex (l : List Token) : Setoid Token :=
  ⟨Reach l, fun _ => .refl, fun h => h.rev, fun h g => h.trans g⟩

abbrev Class (l : List Token) := Quotient (connex l)
def grp (l : List Token) (x : Token) : Class l := Quotient.mk (connex l) x
abbrev Vertex (l : List Token) := {g : Class l // g ∈ l.map (grp l)}

def Own (v : Vertex l) (t : Token) : Prop := t ∈ l ∧ grp l t = v.val

def vtx {t : Token} (h : t ∈ l) : Vertex l :=
  ⟨grp l t, List.mem_map.mpr ⟨t,h,rfl⟩⟩

theorem Own.vtx {t : Token} (h : t ∈ l) : Own (vtx h) t := ⟨h,rfl⟩

theorem Own.link {u v : Vertex l} (a : Own u x) (b : Own v y)
    (n : near x.2 y.2) : u = v := by
  have g : Reach l x y := .step .refl a.1 b.1 n
  apply Subtype.ext
  exact a.2.symm.trans ((Quotient.sound (s := connex l) g).trans b.2)

theorem Own.close {v : Vertex l} (a : Own v x) (b : Own v y) (len : l.length ≤ 6) :
    x.2.exp ≤ y.2.exp + 4480 := by
  have g : Reach l y x := Quotient.exact (s := connex l) (b.2.trans a.2.symm)
  exact g.bound b.1 len

noncomputable def rep (v : Vertex l) : Token :=
  Classical.choose (List.mem_map.mp v.property)

theorem rep_own (v : Vertex l) : Own v (rep v) :=
  Classical.choose_spec (List.mem_map.mp v.property)

private theorem lift_bound {t : List Token} (h : ∀ v : Vertex l, v.val ∈ t.map (grp l)) :
    AtMost (Vertex l) t.length := by
  intro s nd
  have sub : s.map Subtype.val ⊆ t.map (grp l) := by
    intro x m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact h v
  have nd' : (s.map Subtype.val).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne eq => ne (Subtype.ext eq)) nd)
  simpa only [List.length_map] using nd'.length_le_of_subset sub

theorem vertex_bound (h : l.length ≤ n) : AtMost (Vertex l) n := by
  intro s nd
  exact Nat.le_trans (lift_bound (t := l) (fun v => v.property) s nd) h

/-- If the signs (or colours) differ in a group, one token can be removed from
the image list without losing any vertex. -/
theorem vertex_drop {v : Vertex l} (a : Own v x) (b : Own v y) (ne : x ≠ y)
    (h : l.length ≤ n + 1) : AtMost (Vertex l) n := by
  have p := List.perm_cons_erase a.1
  have m : y ∈ l.erase x := (List.mem_cons.mp (p.mem_iff.mp b.1)).resolve_left (Ne.symm ne)
  have sub : ∀ u : Vertex l, u.val ∈ (l.erase x).map (grp l) := by
    intro u
    obtain ⟨s,sm,su⟩ := List.mem_map.mp u.property
    rcases List.mem_cons.mp (p.mem_iff.mp sm) with rfl | g
    · exact List.mem_map.mpr ⟨y,m,b.2.trans (a.2.symm.trans su)⟩
    · exact List.mem_map.mpr ⟨s,g,su⟩
  intro s nd
  have z := lift_bound sub s nd
  have q := p.length_eq
  simp only [List.length_cons] at q
  omega

end Fixed.Four
