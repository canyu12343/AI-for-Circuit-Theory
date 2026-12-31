import BgCore

namespace LP
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500

theorem count_zero (k:Nat) : count k 0=0:=by cases k <;> simp [count]

theorem count_succ (k a:Nat) :
    count (k+1) a=count k a+(if a.testBit k then 1 else 0):=by
  induction k generalizing a with
  | zero=>
    rw [count,count,count,Nat.testBit_zero]
    split <;> split <;> simp_all <;> omega
  | succ k ih=>
    by_cases e:a=0
    · subst a;simp [count_zero]
    rw [count,ite_eq_right e,ih,Nat.testBit_succ]
    conv => rhs;lhs;rw [count,ite_eq_right e]
    omega

theorem count_union (k a b:Nat) :
    count k (a ||| b)+count k (a &&& b)=count k a+count k b:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [count_succ,count_succ,count_succ,count_succ,Nat.testBit_or,Nat.testBit_and]
    cases a.testBit k <;> cases b.testBit k <;> simp <;> omega

theorem count_mono {x y:Nat} (k:Nat) (h:∀i,x.testBit i=true→y.testBit i=true) :
    count k x≤count k y:=by
  induction k with
  | zero=>exact Nat.le_refl 0
  | succ k ih=>
    rw [count_succ,count_succ]
    by_cases t:x.testBit k=true
    · rw [ite_eq_left t,ite_eq_left (h k t)];omega
    rw [ite_eq_right t];omega

theorem count_at_least {d k a:Nat} (t:d≤k) (u:∀i,i<d→a.testBit i=true) : d≤count k a:=by
  induction k generalizing d with
  | zero=>omega
  | succ k ih=>
    rw [count_succ]
    rcases Nat.eq_or_lt_of_le t with rfl|l
    · have s:=ih (d:=k) (Nat.le_refl _) fun i l=>u i (by omega)
      rw [ite_eq_left (u k (by omega))]
      omega
    have:=ih (show d≤k by omega) u
    omega

theorem coverage_count {d a:Nat} (lo:d≤27) (v:a%2^d=2^d-1) : d≤count 27 a:=by
  apply count_at_least lo
  intro i h
  have e:=congrArg (fun t:Nat=>t.testBit i) v
  simpa only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true h,
    Bool.true_and] using e

theorem coverage_step (H:List Nat) (A z:Nat) (X:List Nat) :
    coverage H A (z::X)=mark H A z ||| coverage H A X:=rfl

variable {c:Step} {L:Path} {H X:List Nat} {A v d:Nat} {nine:Bool}

theorem coverage_mem {z:Nat} (m:z∈X) (i:Nat) (bit:(mark H A z).testBit i=true) :
    (coverage H A X).testBit i=true:=by
  induction X with
  | nil=>simp at m
  | cons t X ih=>
    rw [coverage_step,Nat.testBit_or,Bool.or_eq_true_iff]
    rcases List.mem_cons.mp m with rfl|h
    · exact Or.inl bit
    exact Or.inr (ih h)

structure Evidence (nine:Bool) (H:List Nat) (A d v:Nat) : Prop where
  available:∀x∈pool nine H,avail nine H x=true
  blank:∀x∈roots nine,x∉H→mark H A x=0
  hits:d≤count 27 (coverage H A (required H))
  fees:v+((required H).map (deduction H A)).sum≤d+((required H).map width).sum
  check:∀z∈required H,passed nine H A z=true

theorem proof_of_check (test:verify nine H A d v=true) : Evidence nine H A d v:=by
  simp only [verify,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true_iff,List.contains_iff_mem,beq_iff_eq] at test
  obtain ⟨⟨⟨m,t⟩,u,w,v⟩,q⟩:=test
  exact ⟨m,fun x a nx=>(t x a).resolve_left nx,coverage_count u w,v,q⟩

theorem Evidence.reached {u:Nat} (data:Evidence nine H A d v) (h:Here nine H X u)
    {i:Nat} (b:(mark H A u).testBit i=true) :
    (coverage H A X).testBit i=true:=by
  rcases h with hit|⟨f,g⟩
  · exact coverage_mem hit i b
  rw [data.blank u f g,Nat.zero_testBit] at b
  contradiction

theorem Evidence.local_fee (data:Evidence nine H A d v)
    (s:Sound c) (px:Here nine H X c.x) (py:Here nine H X c.y)
    (k:skip H c.x c.y c.z=false)
    (sub:X⊆required H) (m:c.z∈required H) :
    debit c + count 27 (coverage H A (c.z::X)) ≤
    deduction H A c.z + count 27 (coverage H A X):=by
  have mem {u:Nat} (h:Here nine H X u) : u∈pool nine H:=by
    rw [pool,List.mem_append]
    exact h.elim (fun a=>Or.inr (sub a)) (fun a=>Or.inl a.1)
  have chk:=data.check _ m
  rw [passed,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at chk
  have bound:=s.payment (chk.2 _ (mem py)) (data.available _ (mem px)) k chk.1
  have weak:count 27 (mark H A c.z &&& (mark H A c.x ||| mark H A c.y))≤
      count 27 (mark H A c.z &&& coverage H A X):=by
    apply count_mono
    intro i b
    rw [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true_iff,Bool.or_eq_true_iff] at b
    rw [Nat.testBit_and,Bool.and_eq_true_iff]
    exact ⟨b.1,b.2.elim (data.reached px) (data.reached py)⟩
  rw [coverage_step,deduction]
  rw [lower] at bound
  have:=count_union 27 (mark H A c.z) (coverage H A X)
  omega

theorem coverage_perm {X Y:List Nat} (pa:X.Perm Y) (H:List Nat) (A:Nat) :
    coverage H A X=coverage H A Y:=by
  induction pa with
  | nil=>rfl
  | cons a _ ih=>rw [coverage_step,coverage_step,ih]
  | swap a b t=>
    simp only [coverage_step]
    rw [←Nat.or_assoc,Nat.or_comm (mark H A b),Nat.or_assoc]
  | trans _ _ a b=>exact a.trans b

theorem Evidence.sum (data:Evidence nine H A d v) (h:Ready nine H L)
    (sub:outputs L⊆required H) :
    (L.map debit).sum+count 27 (coverage H A (outputs L)) ≤
    ((outputs L).map (deduction H A)).sum:=by
  induction h with
  | nil=>change 0+count 27 0≤0;decide +kernel
  | @cons c L _ s x y z ih=>
    have sb:outputs L⊆required H:=fun _ m=>sub (List.mem_cons_of_mem _ m)
    have local1:=data.local_fee s x y z sb (sub (by simp [outputs]))
    have tail:=ih sb
    change ((c::L).map debit).sum+count 27 (coverage H A (c.z::outputs L)) ≤
      ((c.z::outputs L).map (deduction H A)).sum
    simp only [List.map_cons,List.sum_cons]
    omega

def Gap (L:Path) (v:Nat) :=
  v+(L.map debit).sum ≤ ((outputs L).map width).sum

theorem Covered.lower (cert:Covered nine H v) (h:Ready nine H L)
    (pa:(outputs L).Perm (required H)) : Gap L v:=by
  obtain ⟨a,d,e⟩:=cert
  have data:=proof_of_check e
  have bound:=data.sum h pa.subset
  rw [coverage_perm pa,sum_perm pa] at bound
  rw [Gap,sum_perm pa]
  have:=data.hits
  have:=data.fees
  omega

#print axioms Covered.lower
end LP
