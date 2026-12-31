import ByClassify
namespace WordBits.Frontier
open WordBits.One WordBits.ByCase
set_option maxHeartbeats 1900000
variable {a b d e h i j k m n p q r u w D H L:Nat} {x y z:Int} {l t g:Net} {c:Cell} {s:Int→Nat}

variable {u₀ B:Int} {xs ys:List Int}

def waiver (w q:Nat) (x z:Int) : Int := if z=x then (w:Int)-q else 0

def levy (w q:Nat) (x y z:Int) : Int :=
  (span z:Int)-q-waiver w q x z-waiver w q y z

def line (w q:Nat) (u₀ B x y z:Int) : Int :=
  if z=u₀ then B else levy w q x y z

def losses (w q:Nat) (x:Int) (xs:List Int) : Int :=
  if x∈xs then (w:Int)-q else 0

theorem levy_sum (nd:xs.Nodup) :
    (xs.map (levy w q x y)).sum =
      (xs.map (fun z=>(span z:Int)-q)).sum-losses w q x xs-losses w q y xs:=by
  induction xs with
  | nil=>simp [losses]
  | cons z xs ih=>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih rest,levy,waiver,losses,List.mem_cons]
    by_cases a:z=x
    · subst x
      by_cases b:z=y
      · subst y;simp [fresh];omega
      simp [fresh,b,Ne.symm b];omega
    by_cases b:z=y
    · subst y;simp [fresh,a,Ne.symm a];omega
    simp [a,b,Ne.symm a,Ne.symm b];omega

theorem full (v:Valid a k) (q:Nat) :
    ((targets a k).map (fun z=>(span z:Int)-q)).sum=(k:Int)*((a:Int)+k-1-q):=by
  induction k with
  | zero=>simp [targets]
  | succ k ih=>
    have:=v.large
    rw [targets,List.map_cons,List.sum_cons,ih v.sub,span_M (by omega)]
    simp only [Int.natCast_succ,Int.natCast_add,Int.natCast_mul,
      Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_one,Int.one_mul]
    omega

theorem line_sum (away:u₀∉xs) :
    (xs.map (line w q u₀ B x y)).sum=(xs.map (levy w q x y)).sum:=by
  have e:xs.map (line w q u₀ B x y)=xs.map (levy w q x y):=by
    apply List.map_inj_left.mpr
    intro z m
    exact ite_eq_right (show z≠u₀ from fun t=>away (t ▸ m))
  rw [e]

theorem reorder (f:Int→Int) (p:xs.Perm ys) :
    (xs.map f).sum=(ys.map f).sum:=by
  induction p with
  | nil=>rfl
  | cons _ _ ih=>simp only [List.map_cons,List.sum_cons,ih]
  | swap=>simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ a b=>exact a.trans b

def Ordinary (n q:Nat) (u₀ x y:Int) (l:Net) : Prop :=
  ∀c∈l,c.z≠u₀→(span c.z:Int)-q≤delta n c ∨ c.z=x ∨ c.z=y

theorem collect (cl:Clean a n w u₀ l) (small:q≤w)
    (ord:Ordinary n q u₀ x y l)
    (fee:∀c∈l,c.z=u₀→B≤delta n c)
    (safe:B=0 ∨ ∀i,InBand a i→¬Pick i u₀)
    (pend:Pending a u₀ l d) :
    ((labels l).map (line w q u₀ B x y)).sum≤total (delta n) l-d:=by
  induction l generalizing d with
  | nil=>
    have e:d=0:=by simpa [Pending,labels] using pend
    simp [total,labels,e]
  | cons c l ih=>
    have old (d:Nat):=ih (d:=d) cl.tail (fun j m=>ord j (List.mem_cons_of_mem _ m))
      (fun j m=>fee j (List.mem_cons_of_mem _ m))
    rw [show labels (c::l)=c.z::labels l by rfl,List.map_cons,List.sum_cons,line,total_cons]
    by_cases eq:c.z=u₀
    · rw [ite_eq_left eq]
      have:=old (d:=0) (.inl rfl)
      have:=(helper_step cl eq pend).1
      have:=fee c List.mem_cons_self eq
      rcases safe with e|no
      · omega
      rcases pend with e|⟨_,j,_,hj,_,_,pk,_⟩
      · omega
      exact (no j hj pk).elim
    rw [ite_eq_right eq]
    obtain ⟨i,hi,out⟩:=cl.pool List.mem_cons_self eq
    obtain ⟨d',p,bal⟩:=target_step cl out hi eq pend
    have:=old _ p
    have cap:span c.z≤w:=by
      have:=cl.high;have:=hi.1
      exact (cl.step.1.out.range (by have:=WordBits.large (i:=i) (by omega);omega)).2.2.2
    have eff:levy w q x y c.z≤max (delta n c) 0:=by
      unfold levy waiver
      rcases ord c List.mem_cons_self eq with f|f|f <;> omega
    omega

theorem extra_perm (v:Valid a k) (ok:Solves l (targets a k))
    (used:u₀∈labels l) (away:u₀∉targets a k)
    (len:l.length=k+1) : (labels l).Perm (u₀::targets a k):=by
  refine exact_cover (List.nodup_cons.mpr ⟨away,nodup _ _⟩) ?_ ?_
  · intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact used
    exact covered v ok m
  rw [labels,List.length_map,List.length_cons,len,count];omega

theorem invoice (v:Valid a k) (ok:Solves l (targets a k))
    (used:u₀∈labels l) (away:u₀∉targets a k) (len:l.length=k+1)
    (cl:Clean a n w u₀ l) (small:q≤w)
    (ord:Ordinary n q u₀ x y l)
    (fee:∀c∈l,c.z=u₀→B≤delta n c)
    (safe:B=0 ∨ ∀i,InBand a i→¬Pick i u₀) :
    B+(k:Int)*((a:Int)+k-1-q)-losses w q x (targets a k)-losses w q y (targets a k)≤
      total (delta n) l:=by
  have f:=collect cl small ord fee safe (d:=0) (.inl rfl)
  rw [reorder _ (extra_perm v ok used away len),List.map_cons,List.sum_cons,
    line_sum away,levy_sum (nodup a k),full v] at f
  have t:line w q u₀ B x y u₀=B:=by simp [line]
  rw [t] at f
  omega

theorem shallow_fee (cl:Clean a n w u₀ l) :
    ∀c∈l,c.z=u₀→0≤delta n c:=by
  intro c m e
  obtain ⟨t,g,_⟩:=cl.at_cell m
  have:=(helper_step g e (d:=0) (.inl rfl)).1
  omega

theorem Size.bill (h:Size k D H L) (v:Valid a k) (hw:w+2=a+2*k) (big:5≤k) :
    need w H L≤(k:Int)*((a:Int)+k-1-1)-2*((w:Int)-1):=by
  have hk:=v.span;have par:=v.even
  have len:=h.last;have hi:=h.count
  have:=Nat.mul_le_mul_right (H-1) h.step
  have prop:H≤k-3:=by omega
  have small:((k:Int)≤(L:Int)*H):=by
    have:=h.full;have t:((L*H:Nat):Int)=(L:Int)*H:=by simp
    omega
  have t:=Int.mul_le_mul_of_nonneg_right small (show 0≤(H:Int)-1 by omega)
  rw [Int.mul_assoc] at t
  have f:=Int.mul_le_mul_of_nonneg_right (show (H:Int)≤(k:Int)-3 by omega)
    (show 0≤(a:Int)+k-2 by omega)
  have hw':(w:Int)+2=(a:Int)+2*k:=by omega
  have e:=congrArg ((H:Int)*·) hw'
  unfold need
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_one] at f t e ⊢
  rw [Int.mul_comm (k:Int) H] at t
  rw [Int.mul_left_comm (H:Int) 2] at e
  omega

#print axioms invoice
#print axioms Size.bill
end WordBits.Frontier
