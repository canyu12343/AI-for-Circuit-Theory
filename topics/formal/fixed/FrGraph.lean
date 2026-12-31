import FrCycles
import FrCoverage

/-! Passage from the arithmetic contacts to the finite coloured graph. -/
namespace Fixed.Four.Book

variable {B : Book} {l : List Token} {k : Int} {v w : Vertex l} {t : Token} {i : Int}

def Full (B : Book) (l : List Token) : Prop :=
  ∀ {v : Vertex l} {t : Token} {i : Int}, Own v t → i ∈ B.words t.1 →
    ∃ w, ∃ j, B.Touch v w i j

/-- No group can contain two different letters: it would require six different
other groups to carry its six different addresses. -/
theorem mono (len : l.length ≤ 6) (full : B.Full l) (vt : Own v t) :
    (rep v).1 = t.1 := by
  classical
  let L := l.attach.map (fun a => vtx a.property)
  have all (u : Vertex l) : u ∈ L := by
    have a := rep_own u
    exact List.mem_map.mpr ⟨⟨rep u,a.1⟩,List.mem_attach _ _,Subtype.ext a.2⟩
  have incl {x : Token} (vx : Own v x) :
      B.words x.1 ⊆ (L.erase v).map (B.label v) := by
    intro i mi
    obtain ⟨u,j,h⟩ := full vx mi
    have has := (List.mem_erase_of_ne (Ne.symm h.1)).mpr (all u)
    exact List.mem_map.mpr ⟨u,has,h.label len⟩
  by_cases eq : (rep v).1 = t.1
  · exact eq
  have nd : (B.words (rep v).1 ++ B.words t.1).Nodup := by
    refine List.nodup_append.mpr ⟨B.clean _,B.clean _,?_⟩
    rintro x mx _ my rfl
    exact eq (B.site _ _ x mx my)
  have bound := nd.length_le_of_subset
    (List.append_subset.mpr ⟨incl (rep_own v),incl vt⟩)
  rw [List.length_append,B.len,B.len,List.length_map,List.length_erase_of_mem (all v)] at bound
  have n : L.length = l.length := by simp [L]
  omega

theorem Edge.site (len : l.length ≤ 6) (full : B.Full l) (e : B.Edge v w) :
    B.label v w ∈ B.words (rep v).1 := by
  obtain ⟨_,x,_,vx,_,mi,_⟩ := e.touch len
  rw [mono len full vx]
  exact mi

noncomputable def graph (len : l.length ≤ 6) (full : B.Full l) : Contacts (Vertex l) where
  edge := B.Edge
  addr := B.label
  color v := (rep v).1
  rev e := e.rev
  ne e := e.ne
  site a b h := B.site _ _ _ (a.site len full) (h.symm ▸ b.site len full)
  triangle a b c := cycle3 len a b c
  square a b c d _ _ := cycle4 len a b c d

theorem three_colors (len : l.length ≤ 6) (full : B.Full l) (rgb : Rainbow l) :
    (graph len full).ThreeColors := by
  intro c
  obtain ⟨t,mt,tc⟩ := rgb c
  exact ⟨vtx mt, (mono len full (Own.vtx mt)).trans tc⟩

private theorem three (len : l.length ≤ 6) (full : B.Full l) {P : Vertex l → Prop}
    (ok : ∀ i ∈ B.words (rep v).1, ∃ w j, B.Touch v w i j ∧ P w) :
    (graph len full).ThreeAt v P := by
  let L := B.words (rep v).1
  have n : L.length = 3 := B.len _
  have i : 0 < L.length := by omega
  have j : 1 < L.length := by omega
  have k : 2 < L.length := by omega
  have nd := List.pairwise_iff_getElem.mp (B.clean (rep v).1)
  have ij : L[0] ≠ L[1] := nd 0 1 i j (by decide)
  have ik : L[0] ≠ L[2] := nd 0 2 i k (by decide)
  have jk : L[1] ≠ L[2] := nd 1 2 j k (by decide)
  obtain ⟨a,ia,ha,pa⟩ := ok L[0] (List.getElem_mem i)
  obtain ⟨b,ib,hb,pb⟩ := ok L[1] (List.getElem_mem j)
  obtain ⟨c,ic,hc,pc⟩ := ok L[2] (List.getElem_mem k)
  refine ⟨a,b,c,⟨_,_,ha⟩,⟨_,_,hb⟩,⟨_,_,hc⟩,?_,?_,?_,pa,pb,pc⟩
  · change B.label v a ≠ B.label v b
    rwa [ha.label len,hb.label len]
  · change B.label v a ≠ B.label v c
    rwa [ha.label len,hc.label len]
  · change B.label v b ≠ B.label v c
    rwa [hb.label len,hc.label len]

theorem graph_covered (len : l.length ≤ 6) (full : B.Full l) :
    (graph len full).Covered := by
  intro v
  apply three
  intro i mi
  obtain ⟨w,j,h⟩ := full (rep_own v) mi
  exact ⟨w,j,h,trivial⟩

noncomputable def signature (v : Vertex l) : Bool := (rep v).2.pos

def Uniform (l : List Token) : Prop :=
  ∀ {v : Vertex l} {t : Token}, Own v t → signature v = t.2.pos

theorem graph_opposite (len : l.length ≤ 6) (full : B.Full l) (same : Uniform l)
    (p : Proper k (coeffs l)) (z : score k (B.expand l) = 0) :
    (graph len full).Opposite signature := by
  intro v
  apply three
  intro i mi
  have small : (B.expand l).length ≤ 128 := by rw [B.expand_length]; omega
  have hit : (rep v).2.atAddr i ∈ B.expand l :=
    expand_mem.mpr ⟨rep v,(rep_own v).1,i,mi,rfl⟩
  obtain ⟨a,ma,n,ne⟩ := opposite (B.expand_proper p) small z hit
  obtain ⟨y,my,j,mj,rfl⟩ := expand_mem.mp ma
  have diff : signature v ≠ signature (vtx my) := by
    rw [same (Own.vtx my)]
    exact ne
  have e : v ≠ vtx my := fun eq => diff (congrArg signature eq)
  exact ⟨vtx my,j,⟨e,rep v,y,rep_own v,Own.vtx my,mi,mj,n⟩,diff⟩

end Fixed.Four.Book
