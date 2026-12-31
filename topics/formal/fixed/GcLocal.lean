import GcLine

namespace Fixed.Tri
open Ratios Low
open Probes (Block)
variable {x y i j m : Nat} {V Y M l u : Int} {b : Bool} {P : Block}

theorem zeroPair (big : 1≤x) (f : Bin x u) (q : Dyadic V u)
    (g : Gate V V l) : EqM u l 0 := by
  obtain ⟨a,b,k,g⟩ := (g.transfer q q (.same _)).scalePos
  obtain ⟨v,p⟩ := f.move big k
  have z : EqM u u 0 := by unfold EqM;simp
  have e := (z.scale a.weight).plus (z.scale b.weight)
  rw [g,Int.mul_zero,Int.mul_zero,Int.add_zero] at e
  have r := e.scale (2^v)
  rw [←Int.mul_assoc,Int.mul_zero] at r
  have t := (p.right l).rev.chain r
  rwa [Int.one_mul] at t

theorem forceSign (g : Bin x u) (large : 2*d m i<x) (e : y+d m i=2*x)
    {q : Shift} {k : Nat}
    (cl : (k+q.n)%x+5≤x)
    (r : (k+q.n+y)%x=(k+q.n)%x+d m i ∨ (k+q.n+y)%x+d m i=(k+q.n)%x)
    (h : ∀ a∈pair q b y,good u x k a) : b=true := by
  cases b
  · have p := h _ (List.mem_cons_self)
    have t := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
    apply False.elim
    refine signAt (a:=k+q.n) (v:=2^k*(if (q.sign==false) then (2:Int)^q.n else -(2^q.n)))
      g e large cl r p ?_
    simp only [good,Single.dot,←Nat.add_assoc] at t
    have w : -(2^y*(2^k*(if (q.sign==false) then (2:Int)^q.n else -(2^q.n)))) =
        2^k*(if q.sign then (2:Int)^(q.n+y) else -(2^(q.n+y))) := by
      cases z : q.sign <;> simp [Int.pow_add,Int.mul_neg] <;> ac_rfl
    rwa [w]
  rfl

theorem test_mode (hi : i<2*m) (hj : j<2*m)
    (g : Test Gate P V V Y M)
    (r : P.right=T m i ∨ P.last=T m i)
    (w : Width V x) (wt : Width Y y) (mark : Dyadic M (F (h m j)))
    (large : 3*B m<x) :
    Mode x y (d m i) ∧ (y+d m i=2*x → Dyadic Y (F y)) := by
  have hb : 40<B m := by unfold B Q;omega
  obtain ⟨u,a,c⟩ := w
  obtain ⟨f,hf⟩ := wt.rep
  obtain ⟨l,q,n,e⟩ := rightTest g.2.1 g.2.2 r (zeroPair (by omega) a c g.1) hf mark
  obtain ⟨k,t,len,p,ok⟩ := a.cyclic (by omega) (ask_sp hi).far
    (by intro v m;have := ask_span hi _ m;omega) rfl rfl e
  simp only [pair,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,←Nat.add_assoc] at p
  have e2 := recognize (y:=y) hi hj large len p
  have h : 2*d m i<x := by have := d_small hi;omega
  refine ⟨mode_of_mod h e2.1,?_⟩
  intro low
  have fe := forceSign (b:=f) (k:=k) (q:=l) a h low e2.2 e2.1
    (fun _ m => ok _ (List.mem_append_left _ m))
  subst f
  rwa [show F y=value true y by exact Int.add_comm _ _]
end Fixed.Tri
