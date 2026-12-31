import ByFrontier
namespace WordBits.Two
open WordBits.One WordBits.ByCase WordBits.Frontier
set_option maxHeartbeats 1850000
variable {a b d e h i j k m n p q r t u v w:Nat} {x y z:Int} {l g:Net} {c:Cell} {s:Int→Nat}

/-- The per-coefficient ledger. In a duplicate-free graph a coefficient
    is associated to its unique gate and has its gate's signed increment. -/
def charge (n:Nat) (z:Int) : Net→Int
  | []=>0
  | c::l=>if z=c.z then delta n c else charge n z l

def rate (n:Nat) (l:Net) (i:Nat):Int:=charge n (M i) l

theorem recorded (nd:(labels l).Nodup) (m:c∈l) : charge n c.z l=delta n c:=by
  induction l with
  | nil=>exact (List.not_mem_nil m).elim
  | cons d l ih=>
    obtain ⟨fresh,old⟩:=List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|m
    · rw [charge,ite_eq_left rfl]
    have ne:c.z≠d.z:=fun f=>fresh (List.mem_map.mpr ⟨c,m,f⟩)
    rw [charge,ite_eq_right ne,ih old m]

def bill (n:Nat) (l:Net) (xs:List Nat):Int := (xs.map (rate n l)).sum

structure Band (a w i:Nat) : Prop where
  lo:a≤i
  hi:i≤w
  even:i%2=0

def Early (l:Net) (s:Int→Nat) (x:Int) : Prop := x∈1::labels l ∧ s x≤1

structure Frame (a k n w:Nat) (l:Net) (s:Int→Nat) : Prop where
  par:Valid a k
  many:10≤k
  hw:w+2=a+2*k
  hn:w≤n
  ok:Solves l (targets a k)
  fit:Fits l w
  nd:(1::labels l).Nodup
  lv:Levels l s 2

namespace Frame
variable (F:Frame a k n w l s)
include F

theorem range : 20≤a ∧ 38≤w ∧ w+2≤2*a ∧ a+18≤w:=by
  have:=F.par.span;have:=F.par.even;have:=F.many;have:=F.hw
  omega

theorem top : Band a w w:=by
  have:=F.range;have:=F.hw;have:=F.par.even
  exact ⟨by omega,by omega,by omega⟩

theorem of_band (h:Band a w i) : M i∈targets a k:=by
  have:=F.hw;have:=F.par.even
  obtain ⟨_,_,_⟩:=h
  rw [show i=a+2*((i-a)/2) by omega]
  exact index_mem (by omega)

theorem as_band (m:M i∈targets a k) : Band a w i:=by
  obtain ⟨j,h,e⟩:=member m
  have:=M_inj e;have:=F.hw;have:=F.par.even
  exact ⟨by omega,by omega,by omega⟩

theorem on_board (h:Band a w i) : M i∈labels l:=
  covered F.par F.ok (F.of_band h)

theorem gate (m:c∈l) : Proper n w c:=
  F.ok.1.proper (by have:=F.range;have:=F.hn;omega) F.hn F.fit m

theorem quote (m:c∈l) (eq:c.z=M i) : rate n l i=delta n c:=by
  rw [rate,←eq]
  exact recorded (List.nodup_cons.mp F.nd).2 m

theorem parents_early (m:c∈l) : Early l s c.x ∧ Early l s c.y:=by
  obtain ⟨x,y,_⟩:=parents F.ok.1 m
  have:=F.lv c m
  exact ⟨⟨x,by omega⟩,⟨y,by omega⟩⟩

theorem first_inputs (m:c∈l) (lo:s c.z≤1) : c.x=1 ∧ c.y=1:=by
  have eq:∀x∈1::labels l,s x<1→x=1:=by
    intro z mem low
    rcases List.mem_cons.mp mem with e|mem
    · exact e
    obtain ⟨t,mt,rfl⟩:=List.mem_map.mp mem
    have:=(F.lv t mt).1;omega
  have:=F.lv c m
  obtain ⟨x,y,_⟩:=parents F.ok.1 m
  exact ⟨eq _ x (by omega),eq _ y (by omega)⟩

theorem first_shape (e:Early l s x) : x=1 ∨ PlusAux x ∨ ∃j,2≤j ∧ x=M j:=by
  rcases List.mem_cons.mp e.1 with rfl|m
  · exact .inl rfl
  obtain ⟨c,mc,out⟩:=List.mem_map.mp m
  subst x
  obtain ⟨px,py⟩:=F.first_inputs mc e.2
  have big:=Column.large F.ok.1 F.fit F.nd mc
  rcases roots_case (F.gate mc) big px py with f|pl|⟨p,dir⟩
  · exact .inr (.inr ⟨2,by decide,f⟩)
  · exact .inr (.inl pl)
  exact .inr (.inr ⟨_,p,congrArg Cell.z dir⟩)

theorem first_rate (e:Early l s (M i)) (hi:3≤i) : rate n l i=i:=by
  obtain ⟨c,mc,out⟩:=List.mem_map.mp
    ((List.mem_cons.mp e.1).resolve_left (fun eq=>by have:=M_eq1 eq;omega))
  obtain ⟨px,py⟩:=F.first_inputs mc (by rw [out];exact e.2)
  have big:=Column.large F.ok.1 F.fit F.nd mc
  have g:=F.gate mc
  rcases roots_case g big px py with f|pl|⟨p,dir⟩
  · have:=M_eq3 (out.symm.trans f);omega
  · exact (pl.noM (by omega) out).elim
  have:=M_inj ((congrArg Cell.z dir).symm.trans out)
  rw [F.quote mc out,dir,direct_delta g.two p,this]

theorem nonnegative (m:c∈l) : 0≤delta n c:=by
  have hi:=Column.large F.ok.1 F.fit F.nd m
  have g:=F.gate m
  by_cases neg:delta n c<0
  · obtain ⟨_,_,low,eq,_⟩:=g.negative hi neg
    have lo:=Int.mul_le_mul_of_nonneg_left g.left.1 (Int.le_of_lt (pos c.p))
    have:=pos c.p
    have pass:Many.Cong c.p c.z c.y:=⟨-c.x,by rw [Int.mul_neg];omega⟩
    rcases F.first_shape (F.parents_early m).2 with y|⟨b,_,y⟩|⟨j,_,y⟩
    · omega
    · have less:c.p≤b:=by
        by_cases bad:b<c.p
        · have:=up bad;omega
        omega
      have off:Many.Cong b c.y (M 1):=⟨1,by change c.y=1+2^b*1;omega⟩
      have r:=(pass.step (off.cut less)).low g.out hi low
      change _ ∧ c.z=1 at r
      omega
    rw [y] at pass
    have:=(pass.low g.out hi low).2
    omega
  omega

theorem nn (mem:M i∈labels l) : 0≤rate n l i:=by
  obtain ⟨c,m,e⟩:=List.mem_map.mp mem
  rw [F.quote m e]
  exact F.nonnegative m

end Frame
#print axioms Frame.nonnegative
end WordBits.Two
