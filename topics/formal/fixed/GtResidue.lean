import GtSpin

namespace Fixed.Tri.Sweep
open Ratios Low
open Single (ss)

variable {x y a b t m i j k n : Nat} {u : Int}

theorem locate (hi : i<2*m) (hj : j<2*m) (large : 3*B m<x)
    (wt : t≤20) (e : y+d m i=2*x)
    (p : [a%x,(a+y)%x,b%x,(b+h m j)%x].Perm ((ask m i).map (·+t))) :
    a%x=t+d m i ∧ (a+y)%x=t ∧ b%x=t+s m i ∧ (b+h m j)%x=t+(s m i+h m i) := by
  obtain ⟨_,_,small,_⟩ := tag_order hi hj
  have zend := sh_small hi
  have hb : 40 < B m := by unfold B Q;omega
  have l := d_small hi
  have d0 := d_pos m i
  have em : b%x∈ (ask m i).map (·+t) := p.subset (by simp)
  obtain ⟨q,qm,eq⟩ := List.mem_map.mp em
  have cap := ask_span hi _ qm
  have hb0 : (b+h m j)%x=b%x+h m j := by
    rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : b%x+h m j<x)]
  have eh : (b+h m j)%x ∈ (ask m i).map (·+t) := p.subset (by simp)
  obtain ⟨r,rm,er⟩ := List.mem_map.mp eh
  have Y := h_only hi hj (q:=q) ⟨qm,by rw [show q+h m j=r by omega];exact rm,h_pos _ _⟩
  have bm : b%x=s m i+t := by omega
  have bt : (b+h m j)%x=s m i+h m i+t := by omega
  simp only [ask,List.map_cons,List.map_nil,Nat.zero_add] at p
  rw [bm,bt] at p
  have ends : [a%x,(a+y)%x].Perm [t,d m i+t] :=
    (List.perm_append_right_iff [s m i+t,s m i+h m i+t]).mp p
  have ab := ends.subset (a:=a%x) (by simp)
  have ba := ends.subset (a:=(a+y)%x) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ab ba
  have cyc : (a+y)%x+d m i = a%x := by
    have prev : (a+y+d m i)%x=a%x := by
      rw [Nat.add_assoc,e,Nat.two_mul,←Nat.add_assoc,Nat.add_mod_right,Nat.add_mod_right]
    rw [←Nat.mod_add_mod,Nat.mod_eq_of_lt (show (a+y)%x+d m i<x by omega)] at prev
    exact prev
  omega

theorem step (p : (k+a)%x=t+n) (q : (k+b)%x=t) (hx : 0<x) :
    b+n≤a ∨ a+x≤b+n := by
  have f : (k+b+n)%x=(k+a)%x := by
    have h := Nat.mod_lt (k+a) hx
    rw [←Nat.mod_add_mod,q,Nat.mod_eq_of_lt (show t+n<x by omega),p]
  by_cases g : b+n≤a
  · exact .inl g
  right
  apply Classical.byContradiction
  intro r
  have l : b+n-a<x := by omega
  rw [show k+b+n=k+a+(b+n-a) by omega] at f
  rcases wrap (a:=k+a) hx l with v|v <;> omega

/-- The two first positions differ, and the high Y and marker
    positions are separated by at least four powers. -/
theorem pin (hi : i<2*m) (hj : j<2*m) (large : 3*B m<x)
    (e : y+d m i=2*x)
    {l r : Shift} (f : Bin x u)
    (q : EqM u (l.weight*F y+r.weight*F (h m j)) (2^n*T m i)) :
    l.n≠r.n ∧ r.n≠n ∧
    (n+d m i≤l.n ∨ l.n+x≤n+d m i) ∧
    (l.n+y+4≤r.n+h m j ∨ r.n+h m j+4≤l.n+y) := by
  have hb : 40<B m := by unfold B Q;omega
  have hh := sh_small hi
  have sd := tag_order hi hj
  have base : 4≤s m i := by unfold s Q;omega
  have raw : EqM u (ss (pair l true y ++ pair r true (h m j))) (2^n*binary (ask m i)) := by
    rw [sum_append,pair_sum,pair_sum,show value true y=F y by exact Int.add_comm _ _,
      show value true (h m j)=F (h m j) by exact Int.add_comm _ _]
    exact q
  obtain ⟨k,t,ht,hk,p⟩ := spin f (by omega) (ask_sp hi).far
    (by intro z hz;have := ask_span hi _ hz;omega) rfl rfl raw
  simp only [pair,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,←Nat.add_assoc] at p
  obtain ⟨a,b,c,d0⟩ := locate hi hj large ht e p
  refine ⟨?_,?_,step a hk (by omega),?_⟩
  · intro z
    rw [z] at a
    omega
  · intro z
    rw [z] at c
    omega
  rw [Nat.add_assoc] at b d0
  have h := step d0 b (by omega)
  omega

#print axioms pin
end Fixed.Tri.Sweep
