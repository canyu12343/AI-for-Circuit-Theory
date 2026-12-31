import GcOffset
namespace Fixed.Tri
open Low Ratios

variable {m i j k x y : Nat} {N : Net} {z : Int}

theorem fixed_tile (D : Dyadic z (F x)) (b : 2≤x)
    (q : Tile z) (l : 2≤q.gap) : q.gap=x := by
  have eq : F x = binary [0,0+x] := by simp [F,binary]
  rw [eq] at D
  exact q.same ⟨0,x,by omega,D⟩ l b

theorem shortR (g : N.Run Gate m) (u : Labeled N m)
    (hj : j<2*m) (e : T m j=N.R) : False := by
  let W : Part (ask m j) N.R 4 := Part.whole (ask_sp hj).far e rfl
  obtain ⟨v,b,l,_,r,_⟩ := doublet W g.shared (un (g.source 0 (by omega)))
    (un (g.source 1 (by omega)))
  have a := fixed_tile u.1 (by decide) v l
  rw [a] at r
  have f := tag_order hj hj
  have q : g₁<d m j := by unfold g₁ d Q;omega
  simp only [Inc,ask,List.mem_cons,List.not_mem_nil,or_false] at r
  -- The singleton gap is too small to be a difference.
  have p := d_pos m j
  omega

theorem shortZ (g : N.Run Gate m) (ok : N.Has m)
    (hi : i<m) (hj : j<2*m) (e : T m j=N.Z i) : False := by
  obtain ⟨k,_,t⟩ := home g ok hi
  have f := spaced_eq (ask_sp hj) (link_sp k) (e.trans t.symm)
  have := congrArg List.length f
  simp [link,ask] at this

theorem shortL (g : N.Run Gate m) (ok : N.Has m) (u : Labeled N m)
    (hi : i<m) (hj : j<2*m) (e : T m j=N.L i) : False := by
  obtain ⟨k,hk,t⟩ := home g ok hi
  have z : Gate (F (d m j)) (F (h m j)) (N.L i) := by
    rw [←e]
    refine ⟨Shift.one,⟨true,s m j⟩,Shift.one,?_⟩
    simp only [Shift.weight,Shift.one,ite_true,Int.pow_zero,Int.one_mul,T,ask,binary_cons,
        binary_nil,F,Int.mul_add,Int.mul_one,Int.pow_add,Int.add_zero]
    omega
  have r := expand g.shared z (g.lock i hi) (F_width u.1) (F_width u.2.1)
    (F_width (.same _)) (F_width (.same _))
  rw [←t] at r
  exact no_falseT hk hj r

theorem linkGaps (g : N.Run Gate m) (ok : N.Has m) (u : Labeled N m)
    (hi : i<m) (p : Width (N.X i) x) (q : Width (N.Y i) y) (large : 3*B₀ m<x) :
    x+c=y ∨ y+c=x := by
  obtain ⟨k,hk,t⟩ := home g ok hi
  have r := expand g.shared (g.pair i hi) (g.lock i hi)
    (F_width u.1) (F_width u.2.1) p q
  rw [←t] at r
  exact strong hk r large

end Fixed.Tri
