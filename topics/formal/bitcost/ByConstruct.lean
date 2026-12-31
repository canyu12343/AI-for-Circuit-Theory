import ByRoute
namespace WordBits.ByCase
open WordBits.One
set_option maxHeartbeats 1950000
variable {a b d e i j k n p r w:Nat} {x y u z:Int} {l t:Net} {c:Cell}

/-- Executed from right to left. m is the number of targets below the
    center, t the number above it. All descents use the seed 3. -/
def descend (a:Nat) : Nat→Net
  | 0=>[direct a,helper]
  | m+1=>down a::descend (a+2) m

def bank (a m:Nat) : Nat→Net
  | 0=>descend a m
  | h+1=>extend (a+2*m+2*h)::bank a m h

theorem down_ok (hi:2≤i) : (down i).ok:=by
  have:=large hi
  refine ⟨.inl ⟨by change 0<i;omega,rfl⟩,by change 0<M i;omega,odd (by omega),?_⟩
  simp only [down,Op.apply,M,Int.pow_add];omega

theorem down_fit (f:Fits l w) (hi:i+2≤w) : Fits (down i::l) w:=by
  apply insert f
  have:=up hi
  have:=pos w;have:=pos i
  rw [Int.pow_add] at *
  simp only [down,M,Int.pow_zero,Int.one_mul,Int.pow_succ]
  omega

theorem lower_free (hn:2≤n) (hi:2≤i) : delta n (down i)=0:=by
  have hi':2≤i+2:=by omega
  have psi:carry n (down i)=0:=by
    simp only [carry,down,prod hn hi,prod hn hi',three hn]
    split <;> omega
  rw [delta,units,psi]
  simp only [baseCost,down,gain,prod hn hi]
  omega

theorem seed_free (hn:2≤n) : delta n helper=0:=by
  have t:=(exact_prices (i:=2) hn (by decide)).2.1
  unfold delta;omega

theorem upper_two (hn:2≤n) (hi:2≤i) : delta n (extend i)=2:=by
  rw [delta,(exact_prices hn hi).2.2];omega

/-- A reusable construction certificate. -/
structure Built (a k n w b:Nat) (l:Net) : Prop where
  legal:Legal l
  fit:Fits l w
  len:l.length=k+1
  seed:helper∈l
  center:direct b∈l
  covers:∀i:Nat,i<k→M (a+2*i)∈labels l
  left:∀c∈l,c.r=0
  charge:total (delta n) l=a+2*(k-1)

theorem Built.solves (h:Built a k n w b l) : Solves l (targets a k):=by
  refine ⟨h.legal,?_⟩
  intro x m
  obtain ⟨i,t,rfl⟩:=member m
  exact List.mem_cons_of_mem _ (h.covers i t)

variable {m h:Nat}

theorem below (ha:6≤a) (hn:2≤n) (size:a+2*m≤w) :
    Built a (m+1) n w (a+2*m) (descend a m):=by
  induction m generalizing a with
  | zero=>
    obtain ⟨leg,fit⟩:=seed (w:=w) (by omega)
    rw [descend]
    refine ⟨.step leg List.mem_cons_self List.mem_cons_self (direct_ok (by omega)),
      direct_fits fit (by omega),rfl,List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_self,?_,?_,?_⟩
    · intro i t
      rw [show i=0 by omega]
      exact List.mem_cons_self
    · intro c mem
      simp at mem
      rcases mem with rfl|rfl <;> rfl
    rw [total_cons,total_cons,direct_delta hn (by omega),seed_free hn]
    have emp:total (delta n) []=0:=rfl
    omega
  | succ m ih=>
    have s:=ih (a:=a+2) (by omega) (by omega)
    have mx:3∈labels (descend (a+2) m):=List.mem_map.mpr ⟨_,s.seed,rfl⟩
    have my:M (a+2)∈labels (descend (a+2) m):=s.covers 0 (by omega)
    rw [descend]
    refine ⟨.step s.legal (List.mem_cons_of_mem _ mx) (List.mem_cons_of_mem _ my) (down_ok (by omega)),
      down_fit s.fit (by omega),by rw [List.length_cons,s.len],List.mem_cons_of_mem _ s.seed,
      List.mem_cons_of_mem _ ?_,?_,?_,?_⟩
    · rw [show a+2*(m+1)=a+2+2*m by omega]
      exact s.center
    · intro i t
      cases i with
      | zero=>exact List.mem_cons_self
      | succ i=>
        rw [show a+2*(i+1)=a+2+2*i by omega]
        exact List.mem_cons_of_mem _ (s.covers i (by omega))
    · intro c mem
      rcases List.mem_cons.mp mem with rfl|mem
      · rfl
      exact s.left c mem
    rw [total_cons,lower_free hn (by omega),s.charge]
    omega

theorem build (ha:6≤a) (hn:2≤n) (size:a+2*m+2*h≤w) :
    Built a (m+h+1) n w (a+2*m) (bank a m h):=by
  induction h with
  | zero=>exact below ha hn (by omega)
  | succ h ih=>
    have s:=ih (by omega)
    have mx:3∈labels (bank a m h):=List.mem_map.mpr ⟨_,s.seed,rfl⟩
    have my:M (a+2*m+2*h)∈labels (bank a m h):=by
      rw [show a+2*m+2*h=a+2*(m+h) by omega]
      exact s.covers (m+h) (by omega)
    rw [bank]
    refine ⟨.step s.legal (List.mem_cons_of_mem _ mx) (List.mem_cons_of_mem _ my) (extend_ok (by omega)),
      extend_fits s.fit (by omega),by rw [List.length_cons,s.len];omega,List.mem_cons_of_mem _ s.seed,
      List.mem_cons_of_mem _ s.center,?_,?_,?_⟩
    · intro i t
      by_cases eq:i=m+h+1
      · rw [show a+2*i=a+2*m+2*h+2 by omega]
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (s.covers i (by omega))
    · intro c mem
      rcases List.mem_cons.mp mem with rfl|mem
      · rfl
      exact s.left c mem
    rw [total_cons,upper_two hn (by omega),s.charge]
    omega

#print axioms build

end WordBits.ByCase
