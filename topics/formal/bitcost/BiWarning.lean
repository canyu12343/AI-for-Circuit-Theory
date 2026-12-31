import BiSign
import BiClamp
namespace LP.Wide
open WordBits WordBits.Lowpass
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {i j p k:Nat} {x y z e h d b:Int} {l:Net} {c a:Cell} {f:Cell→Int}

variable {n:Nat}

def readSeven:Cell:=⟨1,4103,12,0,.minusL,7⟩
def overSeven:Cell:=⟨61,199,6,0,.plus,4103⟩
def sevenNet:Net:=lp25.take 5 ++ [readSeven,overSeven] ++ lp25.drop 6

def rawCheck:Net→Bool
  | []=>true
  | c::t=>rawCheck t && decide (c.x∈1::labels t ∧ c.y∈1::labels t ∧
      ((0<c.p ∧ c.r=0) ∨ (c.p=0 ∧ 0<c.r)) ∧ 0<c.z ∧ c.z%2=1 ∧
      c.op.apply (2^c.p*c.x) c.y=2^c.r*c.z)

theorem rawValid (h:rawCheck l=true) : Legal l:=by
  induction l with
  | nil=>exact .base
  | cons c t ih=>
    rw [rawCheck] at h
    obtain ⟨d,e⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨x,y,ok⟩:=of_decide_eq_true e
    exact .step (ih d) x y ok

/-- At n=8 the raw shifted and unrestricted signed lower bounds can be
    negative even when all labels are distinct. The capped prices differ. -/
theorem seven : Feasible26 sevenNet ∧ sevenNet.length=26 ∧ Used sevenNet ∧
    readSeven∈sevenNet ∧ units 8 readSeven=0 ∧ indexCost 8 readSeven= -1 ∧
    appendix 8 readSeven= -1 ∧ signedCharge 8 readSeven= -1 ∧
    activeCharge 8 readSeven=1 ∧ jCharge 8 readSeven=0:=by
  have available:∀z∈filter15,z∈1::labels sevenNet:=by decide +kernel
  have fresh:∀c∈sevenNet,c.z∈filter15 ∨ c.z=4103:=by decide +kernel
  have valid:Legal sevenNet:=rawValid (by decide +kernel)
  have u:Used sevenNet:=by
    intro c m ne
    exact ⟨readSeven,by decide +kernel,.inr ((fresh _ m).resolve_left ne).symm⟩
  exact ⟨⟨⟨valid,fun _ m=>available _ m⟩,by decide +kernel,by decide +kernel⟩,
    by decide +kernel,u,by decide +kernel⟩

/-- The same construction can be made with an arbitrarily large shift
    if a previously generated output may be generated again. -/
def inflate (n k:Nat):Cell:=⟨1,5,n+k+12,0,.plus,2^(n+k+12)+5⟩
def recover (n k:Nat):Cell:=⟨1,(inflate n k).z,n+k+12,0,.minusL,5⟩
def duplicate (n k:Nat):Net:=recover n k::inflate n k::lp25

theorem inflate_ok (n k:Nat) : (inflate n k).ok:=by
  have p:=pos (n+k+12)
  refine ⟨.inl ⟨by simp [inflate],rfl⟩,?_,?_,?_⟩
  · rw [inflate];dsimp only;omega
  · change ((2:Int)^(n+k+12)+5)%2=1
    rw [show n+k+12=(n+k+11)+1 by omega,Int.pow_add,Int.pow_one]
    omega
  simp [inflate,Op.apply]

theorem recover_ok (n k:Nat) : (recover n k).ok:=by
  refine ⟨.inl ⟨by simp [recover],rfl⟩,by simp [recover],by simp [recover],?_⟩
  simp [recover,inflate,Op.apply];omega

theorem duplicate_solves (n k:Nat) :
    Solves (duplicate n k) filter15 ∧ (duplicate n k).length=27 ∧
    ¬(1::labels (duplicate n k)).Nodup:=by
  have g:=(paper_standard (n:=8) (by decide)).small
  have p:=g.feasible.1
  have five:5∈1::labels lp25:=p.2 (by decide)
  have old:Legal (inflate n k::lp25):=
    .step p.1 List.mem_cons_self five (inflate_ok n k)
  have valid:Legal (duplicate n k):=
    .step old List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) (recover_ok n k)
  have all:Solves (duplicate n k) filter15:=by
    refine ⟨valid,?_⟩
    intro z m
    have x:=(exact_labels p labels25 (Nat.le_of_eq g.len)).symm.subset m
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))
  refine ⟨all,by rw [duplicate,List.length_cons,List.length_cons,g.len],?_⟩
  intro nd
  have e:=(List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have five':5∈labels lp25:=(List.mem_cons.mp five).resolve_left (by decide)
  exact e (List.mem_cons_of_mem _ five')

theorem fiveMSB (h:8≤n) : msb n 5=n+3:=scale (by decide +kernel) (by omega)

theorem duplicate_fee (h:8≤n) (g:AddRight n b f) (k:Nat) :
    total f (duplicate n k)=total f lp25+2*(b-n)-k-9:=by
  have far:msb n (inflate n k).y<(inflate n k).p:=by
    change msb n 5<n+k+12
    rw [fiveMSB h];omega
  have one:=gap_carry (inflate_ok n k) (n:=n) rfl (Nat.le_of_lt far)
  have op:(inflate n k).op=.plus:=rfl
  have start:f (inflate n k)=b-n:=by
    rw [g.2 _ rfl,tariff,delta,units,baseCost,gain,op,ite_eq_right (by omega),one]
    dsimp only;omega
  have low:carry n (recover n k)=0:=by
    have x:msb n (recover n k).x=n:=WordBits.one (by omega)
    have z:msb n (recover n k).z=n+3:=fiveMSB h
    have p:(recover n k).p=n+k+12:=rfl
    have r:(recover n k).r=0:=rfl
    rw [carry,ite_eq_right (by omega)]
  have exit:f (recover n k)=b-n-k-9:=by
    have z:msb n (recover n k).z=n+3:=fiveMSB h
    have e:gain n (recover n k)=n+k+12:=rfl
    rw [g.2 _ rfl,tariff,delta,units,baseCost,e,z,low]
    omega
  rw [duplicate,total_cons,total_cons,start,exit]
  omega

theorem no_lower_bound (h:8≤n) (g:AddRight n b f) (floor:Int) :
    ∃l,Solves l filter15 ∧ l.length=27 ∧ total f l<floor:=by
  let k:Nat:=(total f lp25+2*(b-n)-floor).toNat
  obtain ⟨ok,len,_⟩:=duplicate_solves n k
  refine ⟨duplicate n k,ok,len,?_⟩
  rw [duplicate_fee h g]
  unfold k
  omega

#print axioms seven
#print axioms no_lower_bound
end LP.Wide
