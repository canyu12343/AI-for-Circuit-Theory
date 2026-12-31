import BhLooseCuts

namespace LP.Loose
open WordBits WordBits.Lowpass WordBits.ByCase
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

variable {q:Bool} {b:Int} {l t:Net} {f:Cell→Int} {H:List Nat} {c:Cell}

structure Rule (q:Bool) (b:Int) (f:Cell→Int) (l:Net) : Prop where
  base:8≤b
  nine:q=false→b=8
  nonneg:∀c∈l,dropped q c=true→0≤f c
  extra:11≤b→∀c∈l,dropped q c=true→b-3≤f c
  ordinary:∀c∈l,dropped q c=false→floorCost b c≤f c
  zero:∀H:List Nat,Frame q l H→1027∉H→Dead q f l→∀c∈trim q l,b+value q c≤f c

def cash (q:Bool) (f:Cell→Int) (c:Cell) := if dropped q c then f c else 0
def paid (q:Bool) (f:Cell→Int) (l:Net) := total (cash q f) l

theorem nonneg_pay (h:∀c∈l,dropped q c=true→0≤f c) :
    0≤paid q f l ∧ (paid q f l=0→Dead q f l) ∧ ∀c∈l,dropped q c=true→f c≤paid q f l:=by
  induction l with
  | nil=>simp [paid,total,Dead]
  | cons c t ih=>
    have k:=ih (fun a m=>h _ (List.mem_cons_of_mem _ m))
    have tail:=k.1
    have src:0≤cash q f c:=by
      rw [cash];split
      · next e=>exact h _ List.mem_cons_self e
      exact Int.le_refl _
    change 0≤cash q f c+paid q f t ∧ (cash q f c+paid q f t=0→Dead q f (c::t)) ∧
      ∀x∈c::t,dropped q x=true→f x≤cash q f c+paid q f t
    refine ⟨by omega,?_,?_⟩
    · intro e a m u
      rcases List.mem_cons.mp m with rfl|v
      · rw [cash,ite_eq_left u] at src e;omega
      exact k.2.1 (by omega) a v u
    intro a m u
    rcases List.mem_cons.mp m with rfl|v
    · rw [cash,ite_eq_left u];omega
    have:=k.2.2 _ v u
    omega

theorem pay_lower (h:∀c∈l,dropped q c=false→floorCost b c≤f c) :
    raw b (keep q l)+paid q f l ≤ total f l:=by
  induction l with
  | nil=>simp [raw,keep,outputs,total,paid]
  | cons c t ih=>
    have old:=ih (fun a m=>h _ (List.mem_cons_of_mem _ m))
    change raw b (keep q (c::t))+(cash q f c+paid q f t) ≤ total f (c::t)
    rw [keep,cash,total_cons];split
    · omega
    next e=>rw [raw_step];have:=h _ List.mem_cons_self (by simpa using e);omega

theorem removed (h:(keep q l).length<l.length) : ∃c∈l,dropped q c=true:=by
  induction l with
  | nil=>contradiction
  | cons c t ih=>
    rw [keep,List.length_cons] at h
    split at h
    · next e=>exact ⟨c,List.mem_cons_self,e⟩
    rw [List.length_cons] at h
    obtain ⟨a,m,n⟩:=ih (by omega)
    exact ⟨a,List.mem_cons_of_mem _ m,n⟩

theorem Rule.payment (r:Rule q b f l) (p:Frame q l H) {v:Nat} (g:Gap (keep q l) v) :
    (25+(H.length:Int))*b+(v:Int)+paid q f l≤total f l:=by
  have lb:=g.cost b
  rw [p.length,Int.natCast_add] at lb
  exact Int.le_trans (Int.add_le_add lb (Int.le_refl _)) (pay_lower r.ordinary)

theorem Rule.high (r:Rule q b f l) (p:Frame q l H) (m:2≤H.length)
    (h:High (keep q l) H) : 27*b+34≤total f l:=by
  have nn:=(nonneg_pay r.nonneg).1
  have price:=pay_lower r.ordinary
  have val:raw b (keep q l)≤total f l:=by omega
  rw [raw,p.length,Int.natCast_add] at val
  have u:=Int.mul_nonneg (show 0≤(H.length:Int)-2 by omega) (show 0≤b-8 by have:=r.base;omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at u
  rw [Int.add_mul] at val
  unfold High at h
  omega

theorem floor_value (b:Int) (c:Cell) : floorCost b c=b+value true c:=by
  have z:∀x:Int,bump true x=0:=by simp [bump]
  simp only [floorCost,debit,reduced,carry8,value,z,Nat.add_zero]
  split <;>simp <;>omega

theorem Rule.comparison (r:Rule q b f l) (m:c∈l) (a:Local c) :
    tariff 8 b c ≤ f c:=by
  have free:∀z∈1::paired,z.toNat∉subgroup q:=by cases q <;> decide +kernel
  have dc:dropped q c=false:=by
    have v:¬dropped q c=true:=fun h=>free _ a.z (dropped_iff.mp h).1
    simpa using v
  have price:=r.ordinary c m dc
  rw [floor_value,offset_eq a] at price
  rw [as_cutless (.inr (Nat.le_of_lt (a.gap (n:=8) (by decide)).1)),
    a.cutless_eq (by decide)]
  exact price

theorem Rule.compare {D:List Int} {v:Int} {d:Nat} {w:Net}
    (r:Rule q b f l) (sub:t⊆l) (ok:Solves t D) (nd:(1::D).Nodup)
    (small:D⊆paired) (len:t.length≤D.length)
    (old:OptimumAt D D.length w (tariff 8 b) v d) :
    v≤total f t ∧ (total f t=v→AtDepth t d):=by
  have a:=old.2.2.2.2.2 t ok len
  have bound:=a.2.1
  have loc:∀c∈t,tariff 8 b c≤f c:=fun c m=>r.comparison (sub m) (Local.tag ok nd small len m)
  have cmp:total (tariff 8 b) t≤total f t:=by
    clear a bound ok len sub
    induction t with
    | nil=>exact Int.le_refl _
    | cons c t ih=>
      rw [total_cons,total_cons]
      exact Int.add_le_add (loc c List.mem_cons_self) (ih fun _ m=>loc _ (List.mem_cons_of_mem _ m))
  exact ⟨Int.le_trans bound cmp,fun e=>a.2.2 (by omega)⟩

theorem Rule.c25 (r:Rule q b f l) (ok:Solves l filter15) (len:l.length=25) :
    25*b+59≤total f l ∧ (total f l=25*b+59→AtDepth l 9):=
  r.compare (fun _ m=>m) ok labels25 (by decide +kernel) (Nat.le_of_eq len)
    (minimum25 (by decide : 5≤8) (base_charge 8 b))

theorem Rule.c26 (r:Rule q b f l) (sub:t⊆l) (ok:Solves t augmented) (len:t.length=26) :
    26*b+42≤total f t ∧ (total f t=26*b+42→AtDepth t 6):=
  r.compare sub ok labels26 (by decide +kernel) (Nat.le_of_eq len)
    (minimum_with_3 (by decide : 5≤8) (base_charge 8 b))

theorem Rule.c27 (r:Rule q b f l) (sub:t⊆l) (ok:Solves t paired) (len:t.length=27) :
    27*b+33≤total f t ∧ (total f t=27*b+33→AtDepth t 6):=
  r.compare sub ok labels27 (by decide +kernel) (Nat.le_of_eq len)
    (minimum_with_both (by decide : 5≤8) (base_charge 8 b))

#print axioms Rule.c27
end LP.Loose
