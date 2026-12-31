import BcForced
namespace WordBits
set_option maxHeartbeats 1200000

def targets (a:Nat) : Nat→List Int
  | 0=>[]
  | k+1=>M (a+2*k)::targets a k

def short (a:Nat) : Nat→Net
  | 0=>[]
  | k+1=>direct (a+2*k)::short a k

def long (a:Nat) : Nat→Net
  | 0=>[helper]
  | 1=>[direct a,helper]
  | k+2=>extend (a+2*k)::long a (k+1)

structure Valid (a k:Nat) : Prop where
  large:4≤a
  even:a%2=0
  span:2*k<a+2

variable {a i k w:Nat} {l:Net} {x:Int}
theorem Valid.last (v:Valid a (k+1)) : InBand a (a+2*k) :=
  ⟨by omega,by have:=v.span;omega,by have:=v.even;omega⟩

theorem Valid.sub (v:Valid a (k+1)) : Valid a k :=
  ⟨v.large,v.even,by have:=v.span;omega⟩

theorem count (a k:Nat) : (targets a k).length=k := by
  induction k <;> simp_all [targets]

theorem member (hx:x∈targets a k) : ∃i:Nat,i<k ∧ x=M (a+2*i) := by
  induction k with
  | zero=>exact (List.not_mem_nil hx).elim
  | succ k ih=>
    rcases List.mem_cons.mp hx with rfl|m
    · exact ⟨k,by omega,rfl⟩
    obtain ⟨i,h,e⟩:=ih m
    exact ⟨i,by omega,e⟩

theorem nodup (a k:Nat) : (targets a k).Nodup := by
  induction k with
  | zero=>exact .nil
  | succ k ih=>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro h
    obtain ⟨i,sm,e⟩:=member h
    unfold M at e
    have:=inj (i:=a+2*k) (j:=a+2*i) (by omega)
    omega

theorem Valid.band (v:Valid a k) (t:x∈targets a k) : ∃j,InBand a j ∧ x=M j := by
  obtain ⟨i,h,e⟩:=member t
  exact ⟨_,⟨by omega,by have:=v.span;omega,by have:=v.even;omega⟩,e⟩

theorem Valid.away (v:Valid a k) : 1∉targets a k:=by
  intro t
  obtain ⟨i,hi,e⟩:=member t
  have:=WordBits.large (i:=a+2*i) (by have:=v.large;omega)
  omega

private theorem tight {l r : List Int} (nd : r.Nodup) (sub : r⊆l)
    (size : l.length≤r.length) : l.Perm r := by
  induction r generalizing l with
  | nil =>
    have : l=[] := List.eq_nil_of_length_eq_zero (by simpa using size)
    subst l
    exact .refl _
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have small : xs ⊆ a++b := by
      intro t ht
      have found := List.perm_middle.subset (sub (List.mem_cons_of_mem _ ht))
      exact (List.mem_cons.mp found).resolve_left (fun e => fresh (e ▸ ht))
    have len : (a++b).length≤xs.length := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    exact List.perm_middle.trans ((ih nd small len).cons _)


theorem covered (v:Valid a k) (h:Solves l (targets a k)) : targets a k⊆labels l := by
  intro x hx
  exact (List.mem_cons.mp (h.2 hx)).resolve_left (fun e=>v.away (e ▸ hx))

theorem least (v:Valid a k) (h:Solves l (targets a k)) : k≤l.length := by
  have:= (nodup a k).length_le_of_subset (covered v h)
  simpa [count,labels] using this

theorem mandatory (v:Valid a k) (h:Legal l) (only:labels l⊆targets a k)
    (nd:(labels l).Nodup) : ∀c∈l, ∃j,c=direct j := by
  induction h with
  | base=>simp
  | @step c l before hx hy ok ih=>
    have s:labels l⊆targets a k:=fun _ u=>only (List.mem_cons_of_mem _ u)
    have p:∀z∈1::labels l,InPool a z:=by
      intro z hz
      exact (List.mem_cons.mp hz).imp_right (fun q=>v.band (s q))
    have n:=List.nodup_cons.mp nd
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · obtain ⟨j,hj,e⟩:=v.band (only List.mem_cons_self)
      refine ⟨j,forced v.large hj (p _ hx) (p _ hy) ?_ ok e⟩
      intro eq
      rcases List.mem_cons.mp hx with h|m
      · exact v.away ((eq.trans h) ▸ only List.mem_cons_self)
      exact n.1 (eq.symm ▸ m)
    exact ih s n.2 t m

theorem rigidity (v:Valid a k) (h:Solves l (targets a k)) (b:l.length≤k) :
    (labels l).Perm (targets a k) ∧ ∀c∈l,∃j,c=direct j := by
  have pe:=tight (nodup a k) (covered v h) (by simpa [labels,count] using b)
  exact ⟨pe,mandatory v h.1 pe.subset (pe.symm.nodup (nodup a k))⟩

#print axioms least
#print axioms rigidity
end WordBits
