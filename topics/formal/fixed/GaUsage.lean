import GaSlots
namespace Fixed.Tri
open Ratios Low
open Probes (Block)
variable {m i j a : Nat} {N : Net} {v : Int}

namespace Net
def V (N : Net) (j : Nat) := if j%2=0 then N.X (j/2) else N.Y (j/2)

theorem Ve (N : Net) (i : Nat) : N.V (2*i)=N.X i := by
  simp only [V,show 2*i%2=0 by omega,show 2*i/2=i by omega,ite_true]

theorem Vo (N : Net) (i : Nat) : N.V (2*i+1)=N.Y i := by
  simp only [V,show (2*i+1)%2≠0 by omega,show (2*i+1)/2=i by omega,ite_false]

variable (g : N.Run Gate m)
include g

theorem Run.x0 (le : i≤m) : Gate 1 1 (N.X i) := by
  cases i with
  | zero => rw [g.beginX];exact g.source 2 (by omega)
  | succ i => exact g.newX i (by omega)
theorem Run.single (hj : j<2*m) : Gate 1 1 (N.V j) := by
  unfold V
  split
  · exact g.x0 (by omega)
  exact g.newY _ (by omega)
theorem Run.edge (hj : j<2*m) :
    Test Gate (N.test j) (N.V j) (N.V j) (N.X (j/2+1)) (N.S (j+3)) := by
  rcases Nat.mod_two_eq_zero_or_one j with a|a
  · obtain ⟨i,rfl⟩ : ∃ i, j=2*i := ⟨j/2,by omega⟩
    rw [Ve,show 2*i/2=i by omega]
    exact g.even i (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, j=2*i+1 := ⟨j/2,by omega⟩
  rw [Vo,show (2*i+1)/2=i by omega]
  exact g.odd i (by omega)

theorem Run.Rfour : Few N.R 4 :=
  Few.join g.shared (un (g.source 0 (by omega))) (un (g.source 1 (by omega)))

theorem Run.Lfour (hi : i<m) : Few (N.L i) 4 :=
  Few.join (g.pair i hi) (un (g.x0 (Nat.le_of_lt hi))) (un (g.newY _ hi))

theorem Run.Rtile (hi : i<m) {K : List Nat}
    (p : Far K) (l : K.length=8) (u : binary K=N.Z i) :
    ∃ (a : Tile (N.S 0)) (b : Tile (N.S 1)), 2≤a.gap ∧ 2≤b.gap ∧
      Inc K a.pos a.gap ∧ Inc K b.pos b.gap ∧ a.pos≠b.pos := by
  let W : Part K (N.Z i) 8 := .whole p u l
  obtain ⟨L,_,_⟩ := W.cut (g.lock i hi) g.Rfour (g.Lfour hi)
  exact doublet L g.shared (un (g.source 0 (by omega))) (un (g.source 1 (by omega)))

theorem Run.high (use : N.Hits m v) :
    (∃ t<4*m+15,v=(N.pad t).out) ∨ (∃ i<m,v=N.Z i) ∨
    (∃ j<2*m,v=(N.test j).last) ∨ Short v 4 := by
  rcases use with rfl|rfl|⟨a,ha,rfl⟩|⟨t,ht,p⟩|⟨i,hi,p⟩|⟨j,hj,q⟩
  · exact .inr (.inr (.inr (Few.one.short (by decide))))
  · exact .inr (.inr (.inr (g.Rfour.short (Nat.le_refl _))))
  · exact .inr (.inr (.inr ((un (g.source _ ha)).short (by decide))))
  · rcases (g.install _ ht).light (un (g.source _ (op_range ht))) p with b|b
    · exact .inl ⟨t,ht,b⟩
    exact .inr (.inr (.inr b))
  · right
    rcases p with rfl|rfl|rfl|u
    · exact .inr (.inr ((un (g.newY _ hi)).short (by decide)))
    · exact .inr (.inr ((un (g.newX _ hi)).short (by decide)))
    · exact .inr (.inr ((g.Lfour hi).short (Nat.le_refl _)))
    exact .inl ⟨_,hi,u⟩
  right;right
  rcases test_light (g.edge hj) q (un (g.single hj)) (un (g.newX _ (by omega)))
      (un (g.source _ (by omega))) with b|b
  · exact .inl ⟨j,hj,b⟩
  exact .inr b

theorem Run.prime {K} (p : Far K) (l : K.length=8) (u : Unique K)
    (hit : N.Hits m (binary K)) :
    (∃ t<4*m+15,binary K=(N.pad t).out) ∨ (∃ i<m,binary K=N.Z i) := by
  rcases g.high hit with a|b|⟨j,hj,f⟩|q
  · exact .inl a
  · exact .inr b
  · exact (testShort (g.edge hj) (un (g.single hj)) (un (g.newX _ (by omega)))
      (un (g.source _ (by omega))) u f p l).elim
  exact (notShort p (by omega) rfl q).elim

end Net
end Fixed.Tri
