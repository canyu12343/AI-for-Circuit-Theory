import BiPorts
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {n:Nat}

def dummy (n:Nat) : Cell := ⟨1,1,n+12,0,.plus,2^(n+12)+1⟩
def extra (n:Nat):Net:=dummy n::lp25

theorem dummy_high (n:Nat) : 2048≤(dummy n).z:=by
  have:=WordBits.up (show 11≤n+12 by omega)
  rw [dummy];dsimp only;omega

theorem dummy_ok (n:Nat) : (dummy n).ok:=by
  have h:=dummy_high n
  refine ⟨.inl ⟨by simp [dummy],rfl⟩,by omega,?_,?_⟩
  · change ((2:Int)^(n+12)+1)%2=1
    rw [show n+12=(n+11)+1 by omega,Int.pow_add,Int.pow_one]
    omega
  simp [dummy,Op.apply]

theorem extra_ok (n:Nat) : Feasible26 (extra n) ∧ (extra n).length=26:=by
  have g:=(paper_standard (n:=8) (by decide)).small
  have s:=g.feasible.1
  have perm:=exact_labels s labels25 (Nat.le_of_eq g.len)
  have sol:Solves (extra n) filter15:=by
    refine ⟨.step s.1 List.mem_cons_self List.mem_cons_self (dummy_ok n),?_⟩
    intro z m
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (perm.symm.subset m))
  have away:(dummy n).z∉1::labels lp25:=
    fun x=>no_high (dummy_high _) ((perm.cons 1).subset x)
  have nd:((dummy n).z::1::labels lp25).Nodup:=
    List.nodup_cons.mpr ⟨away,g.feasible.2.2⟩
  have len:(extra n).length=26:=by rw [extra,List.length_cons,g.len]
  exact ⟨⟨sol,(List.Perm.swap _ _ _).nodup nd,Nat.le_of_eq len⟩,len⟩

theorem dummy_gain (h:8≤n) : msb n (dummy n).y<(dummy n).p:=by
  simp [dummy,WordBits.one (by omega:2≤n)]

theorem dummy_charge (h:8≤n) (g:AddRight n b f) : f (dummy n)=b-n:=by
  have p:=dummy_gain h
  have c:=gap_carry (dummy_ok n) rfl (Nat.le_of_lt p)
  have op:(dummy n).op=.plus:=rfl
  rw [g.2 _ rfl,tariff,delta,units,baseCost,gain,op,ite_eq_right (by omega),c]
  dsimp only;omega

theorem dummy_appendix (h:8≤n) (g:AppendixRight n f) : f (dummy n)=1:=by
  rw [g.2 _ rfl,appendix,ite_eq_left ⟨rfl,Nat.le_of_lt (dummy_gain h)⟩]

theorem dummy_active (h:8≤n) : activeCharge n (dummy n)=1:=by
  have p:=dummy_gain h
  have c:=gap_carry (dummy_ok n) rfl (Nat.le_of_lt p)
  have op:(dummy n).op=.plus:=rfl
  have ne:¬(dummy n).p≤position n (dummy n).y:=by rw [position];omega
  rw [activeCharge,maxGain,c,op]
  simp only [ne,reduceCtorEq,or_self,ite_false]
  have r:(dummy n).r=0:=rfl
  omega

def Any26 (b d:Int) (f:Cell→Int) :=
  (∀l,Feasible26 l→l.length=26→min (25*b+59+d) (26*b+42)≤total f l) ∧
  (∃l,Feasible26 l ∧ l.length=26 ∧ total f l=min (25*b+59+d) (26*b+42))

theorem Frontier.plus_dummy (r:Frontier b f) (pay:∀l,Feasible26 l→Reserve b d f l)
    (cheap:f (dummy n)=d) : Any26 b d f:=by
  refine ⟨fun t s k=>(r.all t s).retain k (pay t s),?_⟩
  by_cases lower:25*b+59+d≤26*b+42
  · have q:=extra_ok n
    refine ⟨extra n,q.1,q.2,?_⟩
    rw [extra,total_cons,cheap,r.small.bill]
    omega
  have z:=r.middle
  exact ⟨lp26,⟨z.feasible.1,z.feasible.2.2,Nat.le_of_eq z.len⟩,z.len,by rw [z.bill];omega⟩

theorem manuscript_any (h:8≤n) (g:AddRight n ((n:Int)+1) f) : Any26 ((n:Int)+1) 1 f:=by
  obtain ⟨a,b⟩:=manuscript_wide h g
  exact a.plus_dummy b (n:=n) (by rw [dummy_charge h g];omega)

theorem shifted_any (h:8≤n) (g:AddRight n n f) : Any26 n 0 f:=by
  have pay (t:Net) (_:Feasible26 t) : Reserve n 0 f t:=fun _ _ _ _ _ u=>u.2.2
  exact (shifted_wide h g).plus_dummy pay (n:=n) (by rw [dummy_charge h g];omega)

theorem appendix_any (h:8≤n) (g:AppendixRight n f) : Any26 n 1 f:=by
  obtain ⟨a,b⟩:=appendix_wide h g
  exact a.plus_dummy (fun t _=>b t) (dummy_appendix h g)

theorem active_any (h:8≤n) : Any26 n 1 (activeCharge n):=by
  obtain ⟨a,b⟩:=active_wide h
  exact a.plus_dummy b (dummy_active h)

#print axioms manuscript_any
#print axioms active_any
#print axioms shifted_any
end LP.Wide
