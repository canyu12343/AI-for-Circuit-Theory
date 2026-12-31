import ByStages
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

variable {m h D:Nat} {B:Int} {f:Cell→Int}

theorem short_stage (ha:6≤a) (k:Nat) : Staged (short a k) 1:=by
  let s:Int→Nat:=fun z=>if z=1 then 0 else 1
  refine ⟨s,rfl,?_⟩
  induction k with
  | zero=>exact fun _ m=>(List.not_mem_nil m).elim
  | succ k ih=>
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · have ne:M (a+2*k)≠1:=fun e=>by have:=M_eq1 e;omega
      simp [s,direct,ne]
    exact ih c m

theorem short_depth (ha:6≤a) (hk:3≤k) : Depth (short a k) 1:=by
  refine ⟨short_stage ha k,?_⟩
  rintro D ⟨s,_,edge⟩
  cases k with
  | zero=>omega
  | succ k=>
    have:=edge (direct (a+2*k)) List.mem_cons_self
    omega

theorem median (v:Valid a k) (ha:6≤a) (hk:3≤k)
    (hw:w+2=a+2*k) (hn:w≤n) (hm:m<k) :
    Depth (centered a k m) (1+k/2) ↔ m=k/2 ∨ m=(k-1)/2:=by
  have h:=centered_depth v ha hk hw hn hm
  constructor
  · intro d
    have e:=h.unique d
    unfold height at e;omega
  intro hmid
  have eq:1+k/2=height k m:=by unfold height;omega
  rw [eq];exact h

/-- Every depth attained by a bit-optimal graph, including the isolated
    depth-one option at the exact tariff crossover. -/
theorem spectrum (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) (D:Nat) :
    (∃l:Net,Best w (targets a k) f l ∧ Depth l D) ↔
      (threshold a k≤B ∧ D=1) ∨ (B≤threshold a k ∧ 1+k/2≤D ∧ D≤k):=by
  constructor
  · rintro ⟨l,best,depth⟩
    have norm:=(classification v ha hk hw hn hb p best.1 best.2.1).mp best
    rcases norm with ⟨lt,perm⟩|⟨lt,m,hm,perm⟩
    · exact .inl ⟨lt,((depth_perm perm).mp depth).unique (short_depth ha hk)⟩
    have h:=centered_depth v ha hk hw hn hm
    have eq:=((depth_perm perm).mp depth).unique h
    unfold height at eq
    exact .inr ⟨lt,by omega,by omega⟩
  rintro (⟨lt,rfl⟩|⟨lt,lo,hi⟩)
  · exact ⟨_,(policy v ha hk hw hn hb p).1.mpr lt,short_depth ha hk⟩
  have hm:D-1<k:=by omega
  have eq:D=height k (D-1):=by unfold height;omega
  exact ⟨_,(centered_best v ha hk hw hn hb p hm).mpr lt,
    by have d:=centered_depth v ha hk hw hn hm;rw [←eq] at d;exact d⟩

def LexDepth (w:Nat) (T:List Int) (f:Cell→Int) (D:Nat) : Prop:=
  (∃l:Net,Best w T f l ∧ Depth l D) ∧ ∀l:Net,Best w T f l→∀h:Nat,Staged l h→D≤h

theorem lex_depth (v:Valid a k) (ha:6≤a) (hk:3≤k) (hw:w+2=a+2*k) (hn:w≤n)
    (hb:(w:Int)≤B) (p:AddRight n B f) :
    LexDepth w (targets a k) f (if threshold a k≤B then 1 else 1+k/2):=by
  constructor
  · apply (spectrum v ha hk hw hn hb p _).mpr
    split <;> omega
  intro l best h stages
  have norm:=(classification v ha hk hw hn hb p best.1 best.2.1).mp best
  rcases norm with ⟨lt,perm⟩|⟨_,m,hm,perm⟩
  · rw [ite_eq_left lt]
    exact (short_depth ha hk).2 h ((stage_perm perm).mp stages)
  have e:=(centered_depth v ha hk hw hn hm).2 h ((stage_perm perm).mp stages)
  unfold height at e
  split <;> omega

#print axioms median
#print axioms spectrum
#print axioms lex_depth

end WordBits.ByCase
