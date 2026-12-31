import GaAsk
import FgCover
namespace Fixed.Tri
open Low Ratios
open Probes (Block)
variable {x y z w v : Int} {a b i j m t : Nat} {K : List Nat}
variable {N : Net} {A : Panel} {H : Block}

def Seen (K : List Nat) (x : Int) :=
  ∃ a : Tile x, 2 ≤ a.gap ∧ Inc K a.pos a.gap

theorem seen (W : Part K x 2) :
    ∃ a : Tile x, 2≤a.gap ∧ Inc K a.pos a.gap ∧ a.pos∈W.bits := by
  obtain ⟨a,h,p⟩ := W.tile
  have ma := p.symm.subset (List.mem_cons_self)
  have ua := p.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨a,h,⟨W.mem ma,W.mem ua,a.size⟩,ma⟩

theorem doublet (P : Part K z 4) (g : Gate x y z)
    (l : Few x 2) (r : Few y 2) :
    ∃ (a : Tile x) (b : Tile y), 2≤a.gap ∧ 2≤b.gap ∧
      Inc K a.pos a.gap ∧ Inc K b.pos b.gap ∧ a.pos≠b.pos := by
  obtain ⟨p,q,e⟩ := P.cut (a:=2) (b:=2) g l r
  obtain ⟨a,h,ma,a1⟩ := seen p
  obtain ⟨b,h',mb,b1⟩ := seen q
  exact ⟨a,b,h,h',ma,mb,fun v => P.off e _ a1 (v ▸ b1)⟩

theorem rejectTwins (P : Part K z 4) (g : Gate x x z)
    (l : Few x 2) (s : Unique K) : False := by
  obtain ⟨a,b,h,k,e,u,j⟩ := doublet P g l l
  have q := a.same b h k
  exact j (s e (by rwa [q]))

theorem un (g : Gate 1 1 x) : Few x 2 := Few.join g Few.one Few.one

theorem Panel.Run.light (r : A.Run Gate x) (u : Few x 2) (h : A.Hits v) :
    v=A.out ∨ Short v 4 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|e
  · exact .inr ((un r.one).short (by decide))
  · exact .inr ((un r.two).short (by decide))
  · exact .inr ((un r.three).short (by decide))
  · exact .inr ((Few.join r.l u (un r.one)).short (by decide))
  · exact .inr ((Few.join r.r (un r.two) (un r.three)).short (by decide))
  exact .inl e

theorem Panel.Run.seed_part (r : A.Run Gate x) (u : Few x 2) (ok : Part K A.out 8) :
    Seen K x ∧ (∀ v, A.Hits v → (∃ n, Nonempty (Part K v n))) := by
  obtain ⟨l,q,_⟩ := ok.cut (a:=4) (b:=4) r.o (Few.join r.l u (un r.one))
    (Few.join r.r (un r.two) (un r.three))
  obtain ⟨a,b,_⟩ := l.cut (a:=2) (b:=2) r.l u (un r.one)
  obtain ⟨f,g,_⟩ := q.cut (a:=2) (b:=2) r.r (un r.two) (un r.three)
  obtain ⟨w,h,t,_⟩ := seen a
  refine ⟨⟨w,h,t⟩,?_⟩
  intro v e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,⟨b⟩⟩
  · exact ⟨_,⟨f⟩⟩
  · exact ⟨_,⟨g⟩⟩
  · exact ⟨_,⟨l⟩⟩
  · exact ⟨_,⟨q⟩⟩
  exact ⟨_,⟨ok⟩⟩

theorem testShort (r : Test Gate H x x y z)
    (u : Few x 2) (a : Few y 2) (b : Few z 2) (s : Unique K)
    (v : binary K=H.last) (far : Far K) (n : K.length=8) : False := by
  let W : Part K H.last (4+4) := .whole far v n
  obtain ⟨f,_,_⟩ := W.cut r.2.2 (Few.join r.1 u u) (Few.join r.2.1 a b)
  exact rejectTwins f r.1 u s

theorem notShort {K : List Nat} (p : Far K) (lt : a<K.length)
    (eq : binary K=v) (u : Short v a) : False := by
  obtain ⟨b,h,s⟩ := u
  rw [←eq] at s
  have := s.enough p (.same _)
  omega

theorem test_light (r : Test Gate H x x y z) (use : H.uses v)
    (u : Few x 2) (a : Few y 2) (b : Few z 2) :
    v=H.last ∨ Short v 4 := by
  rcases use with rfl|rfl|e
  · exact .inr ((Few.join r.1 u u).short (by decide))
  · exact .inr ((Few.join r.2.1 a b).short (by decide))
  exact .inl e
end Fixed.Tri
