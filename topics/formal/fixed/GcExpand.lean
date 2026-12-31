import GcWidth
import GcSpare
namespace Fixed.Tri
open Ratios Low
open Single (ss)

variable {x y a b : Nat} {u v z l r s t : Int}

theorem fourRaw (h : Gate u v l) (p : Width u x) (q : Width v y) :
    ∃ w : Digits, ∃ i j : Nat, w.map Prod.snd=[i,i+x,j,j+y] ∧ Dyadic l (ss w) := by
  obtain ⟨f,g,i,j,n,e⟩ := fourSum h (.same _) p q
  refine ⟨pair i f x++pair j g y,i.n,j.n,rfl,?_⟩
  rw [e]
  exact Dyadic.byRight ⟨true,n⟩

theorem fourShift {w : Digits} {i j : Nat}
    (p : w.map Prod.snd=[i,i+x,j,j+y]) (t : Shift) :
    (shiftBy t w).map Prod.snd=[t.n+i,t.n+i+x,t.n+j,t.n+j+y] := by
  have e := congrArg (List.map (t.n+·)) p
  simpa [shiftBy,Function.comp_def,Nat.add_assoc] using e

def Eight (z : Int) (x y a b : Nat) :=
  ∃ w : Digits, ∃ i j k f n : Nat, ss w=2^n*z ∧
    w.map Prod.snd=[i,i+x,j,j+y,k,k+a,f,f+b]

theorem expand (h : Gate u v l) (e : Gate s t r) (g : Gate l r z)
    (p : Width u x) (q : Width v y) (c : Width s a) (d : Width t b) :
    Eight z x y a b := by
  obtain ⟨w,i,j,p1,p2⟩ := fourRaw h p q
  obtain ⟨v,k,f,q1,q2⟩ := fourRaw e c d
  obtain ⟨m,n,o,u⟩ := (g.transfer p2 q2 (.same _)).scalePos
  exact ⟨shiftBy m w++shiftBy n v,m.n+i,m.n+j,n.n+k,n.n+f,o,
    by rw [sum_append,sum_shift,sum_shift,u],
    by rw [List.map_append,fourShift p1,fourShift q1];rfl⟩

def Ends (a b : Nat) := [a,a+b]
def Four (i x j y : Nat) := [i,i+x,j,j+y]

theorem Eight.use {K : List Nat} (r : Eight (binary K) x y a b)
    (h : Far K) (l : K.length=6) :
    ∃ i j k f n : Nat, let L:=Four i x j y++Four k a f b
                       ∀ e∈L, (∀ v∈K,e+70<v+n ∨ v+n+70<e) →
                        L.Perm (e::e::K.map (·+n)) := by
  obtain ⟨w,i,j,k,f,n,z,v⟩:=r
  refine ⟨i,j,k,f,n,?_⟩
  have size : w.length=8 := by
    have p := congrArg List.length v
    simpa using p
  rw [←binary_shift] at z
  change w.map Prod.snd=Four i x j y++Four k a f b at v
  intro L e m q
  have t:=spare size (by simpa using l : (K.map (·+n)).length=6) (h.translate n) z
    (e:=e) (by rwa [v]) (by
      intro t mt
      obtain ⟨u,mu,rfl⟩:=List.mem_map.mp mt
      exact q _ mu)
  rwa [v] at t
end Fixed.Tri
