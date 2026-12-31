import BcPrice
namespace WordBits
set_option maxHeartbeats 1650000
variable {a k n i:Nat} {l:Net}

def identify (u:Int) := direct ((u+1).toNat.log2)
theorem identify_one (i:Nat) : identify (M i)=direct i:=by
  unfold identify M
  rw [Int.sub_add_cancel]
  have eq:((2:Int)^i).toNat=(2:Nat)^i:=by
    have e:((2:Int)^i)=(↑((2:Nat)^i):Int):=by simp
    rw [e,Int.toNat_natCast]
  rw [eq]
  have p:0<(2:Nat)^i:=Nat.pow_pos (by decide)
  have h:((2:Nat)^i).log2=i:=(Nat.log2_eq_iff (by omega)).mpr
    ⟨Nat.le_refl _,by rw [Nat.pow_succ];omega⟩
  rw [h]

theorem identify_targets (a k:Nat) : (targets a k).map identify=short a k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [targets,short,List.map_cons,identify_one,ih]

theorem identify_list (h:∀c∈l,∃i,c=direct i) : (labels l).map identify=l:=by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    obtain ⟨i,rfl⟩:=h x List.mem_cons_self
    have e:=ih (fun _ m=>h _ (List.mem_cons_of_mem _ m))
    change identify (M i)::(labels l).map identify=direct i::l
    rw [identify_one,e]

theorem perm_short (v:Valid a k) (h:Solves l (targets a k)) (b:l.length≤k) :
    l.Perm (short a k) := by
  obtain ⟨p,u⟩:=rigidity v h b
  have e:=p.map identify
  rw [identify_targets,identify_list u] at e
  exact e

def baseline (a k n:Nat):Int:=k*((n:Int)+a+k)
def improved (a k n:Nat):Int:=((k:Int)+1)*n+a+3*k-1
theorem total_cons (u:Cell→Int) (c:Cell) (g:Net) : total u (c::g)=u c+total u g:=by
  simp [total]

theorem short_cost (hn:2≤n) (ha:4≤a) (k:Nat) :
    total (units n) (short a k) = baseline a k n := by
  induction k with
  | zero=>simp [baseline,total,short]
  | succ k ih=>
    rw [short,total_cons,(exact_prices hn (i:=a+2*k) (by omega)).1,ih]
    unfold baseline
    grind

theorem bill (hn:2≤n) (v:Valid a k) (h:Solves l (targets a k)) (b:l.length≤k) :
    l.length=k ∧ total (units n) l=baseline a k n :=
  ⟨Nat.le_antisymm b (least v h),(total_perm (perm_short v h b)).trans (short_cost hn v.large k)⟩

theorem long_cost (hn:2≤n) (ha:4≤a) (k:Nat) :
    total (units n) (long a (k+1))=improved a (k+1) n := by
  induction k with
  | zero=>
    have u:=exact_prices hn (show 2≤a by omega)
    rw [long,total_cons,total_cons,u.1,u.2.1]
    have : total (units n) []=0:=rfl
    simp only [improved,this]
    grind
  | succ k ih=>
    rw [long,total_cons,(exact_prices hn (show 2≤a+2*k by omega)).2.2,ih]
    unfold improved
    grind

#print axioms perm_short
#print axioms bill
#print axioms long_cost
end WordBits
