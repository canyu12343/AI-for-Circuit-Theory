import SkGridGraph
import SkDigits

namespace Single
namespace Digits
variable {t:List Nat} {i k:Nat}

theorem sum_append (a b:List Nat) : ds (a++b)=ds a+ds b:=by
  induction a with
  | nil=>simp [ds]
  | cons i a ih=>rw [List.cons_append,ds_cons,ih,ds_cons,Int.add_assoc]

theorem nonnegative (t:List Nat) : 0≤ds t:=by
  induction t with
  | nil=>exact Int.le_refl _
  | cons i t ih=>
    have pos:0<dot i:=Int.pow_pos (by decide)
    rw [ds_cons]
    omega

theorem bit_bound (nd:t.Nodup) (high:∀j∈t,j<k) : ds t<dot k:=by
  induction k generalizing t with
  | zero=>
    cases t with
    | nil=>decide
    | cons i r=>have:=high i List.mem_cons_self;omega
  | succ k ih=>
    rw [dot_next]
    by_cases m:k∈t
    · have p:=List.perm_cons_erase m
      obtain ⟨mt,clean⟩:=List.nodup_cons.mp (p.nodup nd)
      have low:∀j∈t.erase k,j<k:=by
        intro j mj
        have ne:j≠k:=fun eq=>mt (eq ▸ mj)
        have:=high j (List.mem_of_mem_erase mj)
        omega
      rw [ds_perm p,ds_cons]
      have:=ih clean low
      omega
    have low:∀j∈t,j<k:=by
      intro j mj
      have ne:j≠k:=fun eq=>m (eq ▸ mj)
      have:=high j mj
      omega
    have:=ih nd low
    have pos:0<dot k:=Int.pow_pos (by decide)
    omega

/-- The terms below i fit strictly below the i-th bit. If that bit is
    missing, all remaining terms vanish modulo 2^(i+1). -/
theorem split_absent (nd:t.Nodup) (absent:i∉t) :
    ∃r q:Int,0≤r ∧ r<dot i ∧ ds t=r+dot (i+1)*q:=by
  let p:=fun j:Nat=>decide (j<i)
  let a:=t.filter p
  let b:=t.filter (fun j=>!p j)
  have perm:(a++b).Perm t:=List.filter_append_perm p t
  have low:∀j∈a,j<i:=by
    intro j mj
    exact of_decide_eq_true (List.mem_filter.mp mj).2
  have high:∀j∈b,i+1≤j:=by
    intro j mj
    obtain ⟨m,f⟩:=List.mem_filter.mp mj
    have ne:j≠i:=fun eq=>absent (eq ▸ m)
    have no:¬j<i:=by intro lt;simp [p,lt] at f
    omega
  obtain ⟨q,eq⟩:=divides_ds high
  refine ⟨ds a,q,nonnegative _,bit_bound (List.Pairwise.filter p nd) low,?_⟩
  rw [←ds_perm perm,sum_append,eq]

/-- Bit-by-bit identity with the ordinary binary expansion, at every
    position, independently of any spacing promise other than no repeats. -/
theorem binary (nd:t.Nodup) (i:Nat) : dot i≤ds t % dot (i+1) ↔ i∈t:=by
  have pos:0<dot i:=Int.pow_pos (by decide)
  by_cases m:i∈t
  · have p:=List.perm_cons_erase m
    obtain ⟨mt,clean⟩:=List.nodup_cons.mp (p.nodup nd)
    obtain ⟨r,q,lo,hi,eq⟩:=split_absent clean mt
    rw [ds_perm p,ds_cons,eq,←Int.add_assoc,Int.add_mul_emod_self_left,dot_next,
      Int.emod_eq_of_lt (by omega) (by omega)]
    exact iff_of_true (by omega) m
  obtain ⟨r,q,lo,hi,eq⟩:=split_absent nd m
  rw [eq,Int.add_mul_emod_self_left,dot_next,Int.emod_eq_of_lt lo (by omega)]
  exact iff_of_false (by omega) m

theorem odd (nd:t.Nodup) (zero:0∈t) : ds t%2=1:=by
  have p:=List.perm_cons_erase zero
  obtain ⟨mt,clean⟩:=List.nodup_cons.mp (p.nodup nd)
  obtain ⟨r,q,lo,hi,eq⟩:=split_absent clean mt
  change r<1 at hi
  change ds _=r+2*q at eq
  rw [ds_perm p,ds_cons]
  change (1+ds _)%2=1
  omega
end Digits

namespace SimpleGraph
variable (G:SimpleGraph)

/-- A bound on the number of bits in the actual binary integer, not only
    on the positions used in the sparse representation. -/
def bitLimit := 3*((4*(G.cols*G.cols)*G.cols+1)*(2*((4*G.m)*(4*G.m))*(4*G.m)))

theorem scalar : 0<ds (G.targets G.depth) ∧ ds (G.targets G.depth)%2=1 ∧
    ds (G.targets G.depth)<dot G.bitLimit:=by
  have le:=G.depth_bounds.1
  have nd:=(G.good le).1
  have eq:=Digits.odd nd (G.zero_mem le)
  have:=Digits.nonnegative (G.targets G.depth)
  exact ⟨by omega,eq,Digits.bit_bound nd (fun _ h=>G.polynomial h)⟩

theorem binary (i:Nat) : dot i≤ds (G.targets G.depth)%dot (i+1) ↔
    (G.grid G.depth).valid i:=
  (Digits.binary (G.good G.depth_bounds.1).1 i).trans (G.full G.depth_bounds.1 i)

#print axioms scalar
#print axioms binary
end SimpleGraph
end Single
