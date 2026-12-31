import Std

/- Exact rigidity for a non-adjacent positive binary expansion.
   The candidate may have repeated exponents, mixed signs and arbitrarily
   large shifts.  No bound on the magnitude of the represented integer is
   used. -/
namespace Single

def dot (p : Nat) := (2:Int)^p

def ds (l : List Nat) := (l.map dot).sum

def ss (l : List (Bool × Nat)) :=
  (l.map fun x => if x.1 then dot x.2 else -dot x.2).sum

namespace Digits
variable {i j : Nat} {t u : List Nat} {l r : List (Bool × Nat)}

theorem dot_next (i:Nat) : dot (i+1)=2*dot i:=by
  unfold dot
  rw [Int.pow_succ,Int.mul_comm]

theorem ds_cons (i:Nat) (t:List Nat) : ds (i::t)=dot i+ds t:=rfl
theorem ss_cons (b:Bool) (i:Nat) (l:List (Bool × Nat)) :
    ss ((b,i)::l)=(if b then dot i else -dot i)+ss l:=rfl

private theorem sumPerm {a b:List Int} (p:a.Perm b) : a.sum=b.sum:=by
  induction p with
  | nil=>rfl
  | cons _ _ ih=>rw [List.sum_cons,List.sum_cons,ih]
  | swap _ _ _=>simp only [List.sum_cons];omega
  | trans _ _ i j=>exact i.trans j

theorem ds_perm (p:t.Perm u) : ds t=ds u:=sumPerm (p.map dot)
theorem ss_perm (p:l.Perm r) : ss l=ss r:=
  sumPerm (p.map fun x=>if x.1 then dot x.2 else -dot x.2)

theorem divides (le:i≤j) : dot i ∣ dot j:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
  exact ⟨dot k,Int.pow_add 2 i k⟩

theorem divides_ds (le:∀j∈t,i≤j) : dot i ∣ ds t:=by
  induction t with
  | nil=>exact ⟨0,by change 0=dot i*0;omega⟩
  | cons j r ih=>
    obtain ⟨a,b⟩:=List.forall_mem_cons.mp le
    exact Int.dvd_add (divides a) (ih b)

theorem divides_ss (le:∀x∈l,i≤x.2) : dot i ∣ ss l:=by
  induction l with
  | nil=>exact ⟨0,by change 0=dot i*0;omega⟩
  | cons x r ih=>
    obtain ⟨b,j⟩:=x
    obtain ⟨a,c⟩:=List.forall_mem_cons.mp le
    rw [ss_cons]
    apply Int.dvd_add _ (ih c)
    split
    · exact divides a
    exact Int.dvd_neg.mpr (divides a)

theorem parity {x y:Int} (hx:dot (i+1) ∣ x) (hy:dot (i+1) ∣ y)
    (eq:x=dot i+y ∨ x= -dot i+y) : False:=by
  have dv:=Int.dvd_sub hx hy
  have got:dot (i+1) ∣ dot i:=by
    rcases eq with h|h
    · rwa [show x-y=dot i by omega] at dv
    rw [show x-y= -dot i by omega] at dv
    exact Int.dvd_neg.mp dv
  have pos:0<dot i:=Int.pow_pos (by decide)
  have:=Int.le_of_dvd pos got
  rw [dot_next] at this
  omega

/-- A reduced signed expansion of an integer with least bit i must
    have a term at i.  Its sign is not presumed. -/
theorem matchLow (nd:(l.map Prod.snd).Nodup) (le:∀j∈t,i+1≤j)
    (eq:ss l=dot i+ds t) : ∃(b:Bool) (r:List (Bool × Nat)),l.Perm ((b,i)::r):=by
  have nonempty:l.map Prod.snd≠[]:=by
    intro empty
    have hl:=List.map_eq_nil_iff.mp empty
    subst l
    exact parity (divides_ss (l:=[]) (by simp)) (divides_ds le) (.inl eq)
  let j:=(l.map Prod.snd).min nonempty
  have mem:j∈l.map Prod.snd:=List.min_mem nonempty
  obtain ⟨⟨b,k⟩,m,eqk⟩:=List.mem_map.mp mem
  change k=j at eqk
  subst k
  have low:∀x∈l,j≤x.2:=fun x mx=>List.min_le_of_mem (List.mem_map.mpr ⟨x,mx,rfl⟩)
  let r:=l.erase (b,j)
  have p:l.Perm ((b,j)::r):=List.perm_cons_erase m
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · exact (parity (divides_ss (i:=i+1) (fun x mx=>Nat.le_trans lt (low x mx)))
      (divides_ds le) (.inl eq)).elim
  · rw [same];exact ⟨b,r,p⟩
  have nd':=(p.map Prod.snd).nodup nd
  have fresh:j∉r.map Prod.snd:=(List.nodup_cons.mp nd').1
  have next:∀x∈r,j+1≤x.2:=by
    intro x mx
    have:=low x (List.mem_of_mem_erase mx)
    have ne:x.2≠j:=fun h=>fresh (List.mem_map.mpr ⟨x,mx,h⟩)
    omega
  have hd:dot (j+1) ∣ ss l:=by
    rw [eq]
    exact Int.dvd_add (divides gt) (divides_ds (fun k mk=>by have:=le k mk;omega))
  have h:=ss_perm p
  rw [ss_cons] at h
  apply False.elim
  apply parity hd (divides_ss next)
  split at h <;> omega

/-- A repeated exponent can be eliminated without any restriction on signs.
    Thus it is impossible in a minimum-length representation. -/
theorem shorten (dup:¬(l.map Prod.snd).Nodup) :
    ∃r:List (Bool × Nat),r.length<l.length ∧ ss r=ss l:=by
  induction l with
  | nil=>simp at dup
  | cons x l ih=>
    obtain ⟨b,i⟩:=x
    by_cases m:i∈l.map Prod.snd
    · obtain ⟨⟨c,j⟩,mc,hc⟩:=List.mem_map.mp m
      change j=i at hc
      subst j
      let r:=l.erase (c,i)
      have p:l.Perm ((c,i)::r):=List.perm_cons_erase mc
      have n:=p.length_eq
      rw [List.length_cons] at n
      rw [List.length_cons,ss_cons,ss_perm p,ss_cons]
      by_cases same:b=c
      · subst c
        refine ⟨(b,i+1)::r,by rw [List.length_cons];omega,?_⟩
        rw [ss_cons,dot_next]
        split <;>omega
      refine ⟨r,by omega,?_⟩
      cases b <;> cases c <;> first | contradiction | (simp only [Bool.false_eq_true,ite_false,ite_true];omega)
    obtain ⟨r,lt,eq⟩:=ih (fun h=>dup (List.nodup_cons.mpr ⟨m,h⟩))
    exact ⟨(b,i)::r,by simp only [List.length_cons];omega,by rw [ss_cons,ss_cons,eq]⟩

#print axioms matchLow
#print axioms shorten
end Digits
end Single
