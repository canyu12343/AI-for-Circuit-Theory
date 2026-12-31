import BxOneCarry
namespace WordBits.Column
open WordBits.One
set_option maxHeartbeats 1800000
variable {a b h i j k n p u w:Nat} {x y z r:Int} {l t:Net} {c:Cell}

/-- An available unit at bit h. A non-Mersenne label leaves
    its top position unassigned, even if no carry saving applies. -/
def credit (n h:Nat) (c:Cell) : Bool :=
  decide (gain n c<h ∧ (h<span c.z ∨ (h=span c.z ∧ c.z=M h)))

def debt (n h:Nat) (c:Cell) : Bool :=
  decide (span c.z<h ∧ h≤gain n c)

def residue (h:Nat) (c:Cell) := c.z%2^h

def paid (n h:Nat) (l:Net) := (l.filter (credit n h)).map (residue h)

theorem low_residue (g:Good w x) (hh:2≤h) (e:x%2^h=r)
    (mode:r=M h ∨ x≠r) :
    h<span x ∨ (h=span x ∧ x=M h):=by
  by_cases s:h<span x
  · exact .inl s
  have lt:x<2^h:=by
    by_cases a:x=1
    · have:=up hh;omega
    have:=(g.range (by have:=g.1;omega)).2.1
    have:=up (show span x≤h by omega);omega
  rw [Int.emod_eq_of_lt (by have:=g.1;omega) lt] at e
  have v:x=M h:=e.trans (mode.resolve_right (fun f=>f e))
  exact .inr ⟨by rw [v,span_M hh],v⟩

theorem pass_mod (g:Proper n w c) (hh:2≤h) (high:h≤gain n c) :
    c.z%2^h=c.y%2^h:=by
  obtain ⟨v,eq⟩:=g.pass (by omega)
  obtain ⟨m,em⟩:=Nat.exists_eq_add_of_le high
  rw [eq,em,Int.pow_add,Int.mul_assoc,Int.add_mul_emod_self_left]

theorem paid_tail (c:Cell) (m:r∈paid n h l) : r∈paid n h (c::l):=by
  obtain ⟨d,mem,e⟩:=List.mem_map.mp m
  obtain ⟨mem,b⟩:=List.mem_filter.mp mem
  exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_cons_of_mem _ mem,b⟩,e⟩

/-- Walk backward along the unshifted operand until the first
    producer of the required residue is reached. -/
theorem find_credit (hh:2≤h) (hw:h≤w) (hn:w≤n)
    (cl:Legal l) (fit:Fits l w)
    (mode:r=M h ∨ r∉1::labels l)
    (mx:x∈1::labels l) (e:x%2^h=r) : r∈paid n h l:=by
  have tag:=low_residue (cl.rooted (by omega) fit mx) hh e
    (mode.imp_right (fun no u=>no (u ▸ mx)))
  induction cl generalizing x with
  | base=>
    have t:x=1:=by simpa [labels] using mx
    rw [t,span_one] at tag;omega
  | @step d q old _ my _ ih=>
    have s:1::labels q ⊆ 1::labels (d::q):=by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    have md:r=M h ∨ r∉1::labels q:=mode.imp_right (fun no mz=>no (s mz))
    have go:∀{y:Int}, y∈1::labels q→y%2^h=r→r∈paid n h (d::q):=by
      intro y mem eq
      exact paid_tail _ (ih fit.tail md mem eq
        (low_residue (old.rooted (by omega) fit.tail mem) hh eq
          (md.imp_right (fun no u=>no (u ▸ mem)))))
    rcases List.mem_cons.mp mx with f|m
    · exact go (f ▸ List.mem_cons_self) e
    rcases List.mem_cons.mp m with f|m
    · change x=d.z at f
      subst x
      by_cases low:gain n d<h
      · exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_cons_self,
          decide_eq_true ⟨low,tag⟩⟩,e⟩
      have g:Proper n w d:=by
        have z:=fit d List.mem_cons_self
        exact ⟨hn,by omega,old.rooted (by omega) fit.tail (by assumption),
          old.rooted (by omega) fit.tail my,
          ⟨(show d.ok by assumption).2.1,(show d.ok by assumption).2.2.1,z.1⟩,
          by assumption,z.2.1⟩
      exact go my ((pass_mod g hh (by omega)).symm.trans e)
    exact go (List.mem_cons_of_mem _ m) e

theorem debtor_small (g:Proper n w c) (hi:1<c.z)
    (d:debt n h c=true) : c.z<2^(h-1) ∧ c.z%2^h=c.z:=by
  have p:=of_decide_eq_true d
  have z:=(g.out.range hi).2.1
  have:=up (show span c.z≤h-1 by omega)
  have:=up (show h-1≤h by omega)
  exact ⟨by omega,Int.emod_eq_of_lt (by omega) (by omega)⟩

theorem all_debts (hh:2≤h) (hw:h≤w) (hn:w≤n)
    (cl:Legal l) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (m:c∈l) (d:debt n h c=true) : c.z∈paid n h l:=by
  induction cl with
  | base=>exact (List.not_mem_nil m).elim
  | @step f q old mx my ok ih=>
    obtain ⟨nr,nl⟩:=List.nodup_cons.mp nd
    obtain ⟨nz,nt⟩:=List.nodup_cons.mp nl
    rcases List.mem_cons.mp m with rfl|m
    · have g:Proper n w c:=(Legal.step old mx my ok).proper (by omega) hn fit List.mem_cons_self
      have no:c.z∉1::labels q:=by
        intro mem
        rcases List.mem_cons.mp mem with eq|mem
        · exact nr (List.mem_cons.mpr (.inl eq.symm))
        exact nz mem
      have hi:1<c.z:=by
        have ne:c.z≠1:=fun e=>no (List.mem_cons.mpr (.inl e))
        have:=g.out.1;omega
      have key:=(debtor_small g hi d).2
      have eq:=(pass_mod g hh (of_decide_eq_true d).2).symm.trans key
      exact paid_tail _ (find_credit hh hw hn old fit.tail (.inr no) my eq)
    exact paid_tail _ (ih fit.tail
      (List.nodup_cons.mpr ⟨fun f=>nr (List.mem_cons_of_mem _ f),nt⟩) m)

theorem M_mod (hh:2≤h) (hw:h≤w) : M w%2^h=M h:=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hw
  have e:M (h+v)=M h+2^h*(2^v-1):=by
    rw [M,M,Int.pow_add,Int.mul_sub,Int.mul_one];omega
  rw [e,Int.add_mul_emod_self_left]
  have:=up hh
  exact Int.emod_eq_of_lt (by unfold M;omega) (by unfold M;omega)

theorem coverage (hh:2≤h) (hw:h≤w) (hn:w≤n)
    (cl:Legal l) (fit:Fits l w) (nd:(1::labels l).Nodup)
    (top:M w∈labels l) :
    (l.filter (debt n h)).length+1≤(l.filter (credit n h)).length:=by
  have sub:M h::labels (l.filter (debt n h))⊆paid n h l:=by
    intro z m
    rcases List.mem_cons.mp m with rfl|mz
    · exact find_credit hh hw hn cl fit (.inl rfl) (List.mem_cons_of_mem _ top) (M_mod hh hw)
    obtain ⟨c,mc,rfl⟩:=List.mem_map.mp mz
    obtain ⟨mem,d⟩:=List.mem_filter.mp mc
    exact all_debts hh hw hn cl fit nd mem d
  have unique:(M h::labels (l.filter (debt n h))).Nodup:=by
    refine List.nodup_cons.mpr ⟨?_,(List.nodup_cons.mp nd).2.sublist
      (List.filter_sublist.map Cell.z)⟩
    intro bad
    obtain ⟨c,mc,eq⟩:=List.mem_map.mp bad
    obtain ⟨mem,d⟩:=List.mem_filter.mp mc
    have g:=cl.proper (by omega) hn fit mem
    have hi:1<c.z:=by
      have ne:c.z≠1:=fun e=>(List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨c,mem,e⟩)
      have:=g.out.1;omega
    have p:=of_decide_eq_true d
    change c.z=M h at eq
    rw [eq,span_M hh] at p
    omega
  simpa only [List.length_cons,labels,paid,List.length_map] using unique.length_le_of_subset sub

#print axioms coverage
end WordBits.Column
