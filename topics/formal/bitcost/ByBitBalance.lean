import ByBitCover
namespace WordBits.Column
open WordBits.One
set_option maxHeartbeats 1800000
variable {a b h i j k n p u w:Nat} {x y z r:Int} {l t:Net} {c:Cell}

/-- Sum over levels 2 through u, written as an interval length. -/
def cols (u t:Nat):Int := ((min u t - 1 : Nat):Int)
def ledger (n u:Nat) (c:Cell) : Int :=
  cols u (span c.z)-cols u (gain n c)
    - if gain n c<span c.z ∧ span c.z≤u ∧ c.z≠M (span c.z) then 1 else 0

def bit (n h:Nat) (c:Cell) : Int :=
  (if credit n h c then 1 else 0) - (if debt n h c then 1 else 0)

theorem next_col (hh:1≤h) (i:Nat) : cols (h+1) i=cols h i + if h<i then 1 else 0:=by
  unfold cols
  by_cases a:h<i
  · rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),ite_eq_left a];omega
  rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),ite_eq_right a];omega

theorem step (hh:1≤h) :
    ledger n (h+1) c=ledger n h c+bit n (h+1) c:=by
  have eq:(h+1=span c.z ∧ c.z=M (h+1)) ↔ (h+1=span c.z ∧ c.z=M (span c.z)):=by
    exact ⟨fun ⟨e,f⟩=>⟨e,by rw [←e];exact f⟩,
      fun ⟨e,f⟩=>⟨e,by rw [e];exact f⟩⟩
  simp only [ledger,bit,next_col hh,credit,debt,decide_eq_true_eq,eq]
  by_cases m:c.z=M (span c.z)
  · simp only [eq_true m,ne_eq,not_true_eq_false,and_false,ite_false,and_true]
    clear m
    omega
  simp only [m,ne_eq,not_false_eq_true,and_true,and_false,or_false]
  omega

theorem bit_sum (n h:Nat) (l:Net) :
    total (bit n h) l=((l.filter (credit n h)).length:Int)-(l.filter (debt n h)).length:=by
  induction l with
  | nil=>simp [total]
  | cons c q ih=>
    rw [total_cons,ih,bit,List.filter_cons,List.filter_cons]
    cases a:credit n h c <;> cases b:debt n h c <;> simp <;> omega

theorem large (cl:Legal l) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (mc:c∈l) : 1<c.z:=by
  have ne:c.z≠1:=fun e=>(List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨c,mc,e⟩)
  have pos:=(cl.good fit (List.mem_map.mpr ⟨c,mc,rfl⟩)).1
  omega

theorem zero_sum (hi:∀c∈l,2≤span c.z) : total (ledger n 1) l=0:=by
  induction l with
  | nil=>rfl
  | cons c t ih=>
    rw [total_cons,ih (fun _ m=>hi _ (List.mem_cons_of_mem _ m)),ledger,cols,cols]
    have:=hi c List.mem_cons_self
    omega

theorem inc_sum (hh:1≤h) :
    total (ledger n (h+1)) l=total (ledger n h) l+total (bit n (h+1)) l:=by
  induction l with
  | nil=>simp [total]
  | cons c t ih=>
    rw [total_cons,total_cons,total_cons,ih,step hh]
    omega

theorem columns (hw:1≤w) (hn:w≤n)
    (cl:Legal l) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (top:M w∈labels l) :
    (w:Int)-1≤total (ledger n w) l:=by
  have big:∀c∈l,2≤span c.z:=by
    intro c m
    exact ((cl.good fit (List.mem_map.mpr ⟨c,m,rfl⟩)).range (large cl fit nd m)).2.2.1
  have claim:∀h:Nat,1≤h→h≤w→(h:Int)-1≤total (ledger n h) l:=by
    intro h
    induction h with
    | zero=>omega
    | succ h ih=>
      intro lo hi
      by_cases z:h=0
      · subst h
        rw [zero_sum big];omega
      have:=ih (by omega) (by omega)
      have:=coverage (h:=h+1) (by omega) hi hn cl fit nd top
      rw [inc_sum (by omega),bit_sum]
      omega
  exact claim w hw (Nat.le_refl _)

def exception (n:Nat) (c:Cell) : Bool :=
  decide (c.z=M (span c.z) ∧ 0<gain n c ∧ carry n c≠0)

theorem local_bound (g:Proper n w c) (hi:1<c.z) :
    ledger n w c≤delta n c + if exception n c then 1 else 0:=by
  obtain ⟨_,_,lo,hw⟩:=g.out.range hi
  have:=g.gain_le;have:=g.p
  have c1:0≤carry n c ∧ carry n c≤1:=by unfold carry;split <;> omega
  have neg:span c.z≤gain n c→carry n c=0:=by
    intro h
    by_cases e:carry n c=0
    · exact e
    have z:delta n c<0:=by rw [g.balance];omega
    have f:=g.negative hi z
    have gp:gain n c=c.p:=by rw [gain,f.1]
    have:=g.balance
    omega
  rw [g.balance]
  simp only [ledger,cols,exception,decide_eq_true_eq]
  rw [Nat.min_eq_right hw,Nat.min_eq_right (show gain n c≤w by omega)]
  by_cases eq:c.z=M (span c.z)
  · simp only [eq_true eq,ne_eq,not_true_eq_false,and_false,ite_false,true_and]
    clear eq
    omega
  simp only [eq,ne_eq,not_false_eq_true,and_true,false_and,ite_false]
  omega

theorem aggregate (hw:2≤w) (hn:w≤n)
    (cl:Legal l) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (top:M w∈labels l) :
    (w:Int)-1≤total (delta n) l+(l.filter (exception n)).length:=by
  have claim:∀q:Net,q⊆l→total (ledger n w) q≤total (delta n) q+(q.filter (exception n)).length:=by
    intro q
    induction q with
    | nil=>simp [total]
    | cons d q ih=>
      intro sub
      have m:d∈l:=sub List.mem_cons_self
      have:=ih (fun _ a=>sub (List.mem_cons_of_mem _ a))
      have lb:=local_bound (cl.proper (by omega) hn fit m) (large cl fit nd m)
      rw [total_cons,total_cons,List.filter_cons]
      cases ex:exception n d <;> simp [ex] at lb ⊢ <;> omega
  exact Int.le_trans (columns (by omega) hn cl fit nd top) (claim l (fun _ a=>a))

#print axioms aggregate
end WordBits.Column
