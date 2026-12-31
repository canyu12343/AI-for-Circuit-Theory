import FgBoard
namespace Fixed.Low
open Ratios

structure Tile (x : Int) where
  pos : Nat
  gap : Nat
  size : 0<gap
  val : Dyadic x (binary [pos,pos+gap])

variable {s t : List Nat} {x : Int} {i j : Axis} {n : Nat}

theorem Tile.far (a : Tile x) (h : 2 ≤ a.gap) : Far [a.pos,a.pos+a.gap] := by
  simp [Far];omega

theorem Tile.same (a b : Tile x) (p : 2 ≤ a.gap) (q : 2 ≤ b.gap) : a.gap=b.gap := by
  obtain ⟨u,v,h⟩ := matchLists (a.far p) (b.far q) (a.val.rev.thenEq b.val)
  have h1 := h.subset (List.mem_map_of_mem (List.mem_cons_self : a.pos ∈ [a.pos,a.pos+a.gap]))
  have h2 := h.subset (List.mem_map_of_mem (List.mem_cons_of_mem a.pos
    (List.mem_cons_self : a.pos+a.gap ∈ [a.pos+a.gap])))
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil] at h1 h2
  grind

def Tile.inList (a : Tile x) (s : List Nat) : Prop :=
  a.pos ∈ s ∧ a.pos+a.gap ∈ s

theorem Tile.location (a : Tile x) (p : a.inList (board i)) :
    inDiff i a.gap :=
  ⟨a.pos,p.1,_,p.2,Nat.lt_add_of_pos_right a.size,rfl⟩

theorem Part.tile (s : Part t x 2) :
    ∃ a : Tile x, 2 ≤ a.gap ∧ s.bits.Perm [a.pos,a.pos+a.gap] := by
  have two : ∀ (l : List Nat), l.length=2 → ∃ a b, l=[a,b] := by
    rintro (_|⟨a,_|⟨b,u⟩⟩) h <;> simp at h
    exact ⟨_,_,by rw [h]⟩
  obtain ⟨a,b,h⟩ := two _ s.size
  have g := s.far
  rw [h] at g
  have r := s.val
  rw [h] at r
  simp [Far] at g
  rcases g with g|g
  · let c : Tile x := ⟨a,b-a,by omega,by rwa [show a+(b-a)=b by omega]⟩
    exact ⟨c,by unfold c;simp only;omega,by
      change s.bits.Perm [a,a+(b-a)]
      rw [show a+(b-a)=b by omega,h]⟩
  · have v : Dyadic x (binary [b,a]) := by
      rw [binary_perm (List.Perm.swap _ _ _)]
      exact r
    let c : Tile x := ⟨b,a-b,by omega,by rwa [show b+(a-b)=a by omega]⟩
    exact ⟨c,by unfold c;simp only;omega,by
      change s.bits.Perm [b,b+(a-b)]
      rw [show b+(a-b)=a by omega,h]
      exact List.Perm.swap _ _ _⟩

theorem Part.excludes (P : Part (board i) x n) (j : Nat) : x ≠ ask j := by
  intro h
  rw [ask_eq] at h
  subst x
  have a := P.val
  obtain ⟨u,v,p⟩ := matchLists (ask_far j) P.far a
  have lo := p.subset (List.mem_map_of_mem
    (show 0∈[0,105,40000+j,40000+j+15] by simp))
  have hi := p.subset (List.mem_map_of_mem
    (show 40000+j∈[0,105,40000+j,40000+j+15] by simp))
  obtain ⟨l,ml,e⟩ := List.mem_map.mp lo
  obtain ⟨r,mr,g⟩ := List.mem_map.mp hi
  have := board_small i r (P.mem mr)
  omega
end Fixed.Low
