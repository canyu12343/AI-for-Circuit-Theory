import SkDigitsBase

namespace Single
open Digits

/-- If a positive binary target has no adjacent nonzero bits, then it is
    the unique minimum-length signed expansion up to reordering. -/
theorem rigid_two {t : List Nat} {l : List (Bool × Nat)}
    (ht : t.Pairwise (fun i j => i + 2 ≤ j ∨ j + 2 ≤ i))
    (h : ss l = ds t) (hb : l.length ≤ t.length) :
    l.Perm (t.map (fun i => (true, i))) := by
  suffices step:∀n:Nat,l.length<n→l.Perm (t.map (fun i => (true, i))) from
    step (l.length+1) (by omega)
  intro n
  induction n generalizing t l with
  | zero=>intro short;omega
  | succ n ih=>
    intro short
    by_cases nd:(l.map Prod.snd).Nodup
    case neg=>
      obtain ⟨r,lt,eq⟩:=shorten nd
      have len:=(ih ht (eq.trans h) (by omega) (by omega)).length_eq
      rw [List.length_map] at len
      omega
    by_cases empty:t=[]
    · subst t
      have el:l=[]:=List.length_eq_zero_iff.mp (by rw [List.length_nil] at hb;omega)
      subst l;exact List.Perm.refl _
    let i:=t.min empty
    let u:=t.erase i
    have p:t.Perm (i::u):=List.perm_cons_erase (List.min_mem empty)
    obtain ⟨gap,tail⟩:=List.pairwise_cons.mp (p.pairwise ht (fun m=>m.symm))
    have high:∀j∈u,i+2≤j:=by
      intro j mj
      have small:i≤j:=List.min_le_of_mem (List.mem_of_mem_erase mj)
      have:=gap j mj
      omega
    have nt:=p.length_eq
    rw [List.length_cons] at nt
    rw [ds_perm p,ds_cons] at h
    obtain ⟨b,r,q⟩:=matchLow nd (fun j mj=>by have:=high j mj;omega) h
    have nl:=q.length_eq
    rw [List.length_cons] at nl
    rw [ss_perm q,ss_cons] at h
    cases b
    case true=>
      have eq:ss r=ds u:=by simp only [ite_true] at h;omega
      have perm:=ih tail eq (by omega) (by omega)
      exact (q.trans (perm.cons (true,i))).trans (p.map _).symm
    case false=>
      -- Removing a negative low bit makes the next position mandatory.
      have shift:ss r=dot (i+1)+ds u:=by
        simp only [Bool.false_eq_true,ite_false] at h
        rw [dot_next];omega
      have clean:(r.map Prod.snd).Nodup:=(List.nodup_cons.mp ((q.map Prod.snd).nodup nd)).2
      obtain ⟨c,s,z⟩:=matchLow clean high shift
      have nr:=z.length_eq
      rw [List.length_cons] at nr
      rw [ss_perm z,ss_cons] at shift
      cases c
      case true=>
        -- The opposite signs cancel the desired low bit in two terms.
        have eq:ss s=ds u:=by simp only [ite_true] at shift;omega
        have len:=(ih tail eq (by omega) (by omega)).length_eq
        rw [List.length_map] at len
        omega
      case false=>
        -- Two negative terms would force a negative term in the shorter
        -- minimum expansion of the residual positive target.
        have eq:ss ((false,i+2)::s)=ds u:=by
          rw [ss_cons,show dot (i+2)=2*dot (i+1) from dot_next (i+1)]
          simp only [Bool.false_eq_true,ite_false] at shift ⊢
          omega
        have perm:=ih tail eq (by rw [List.length_cons];omega) (by rw [List.length_cons];omega)
        have bad:(false,i+2)∈u.map (fun j=>(true,j)):=perm.subset List.mem_cons_self
        simp at bad

/-- A minimum number of signed powers of two is forced by non-adjacency. -/
theorem weight_two {t : List Nat} {l : List (Bool × Nat)}
    (ht : t.Pairwise (fun i j => i + 2 ≤ j ∨ j + 2 ≤ i))
    (h : ss l = ds t) : t.length ≤ l.length := by
  by_cases le:l.length≤t.length
  · have len:=(rigid_two ht h le).length_eq
    rw [List.length_map] at len
    omega
  omega

theorem rigid {t : List Nat} {l : List (Bool × Nat)}
    (ht : t.Pairwise (fun i j => i + 3 ≤ j ∨ j + 3 ≤ i))
    (h : ss l = ds t) (hb : l.length ≤ t.length) :
    l.Perm (t.map (fun i => (true, i))) :=
  rigid_two (ht.imp (by intros;omega)) h hb

#print axioms rigid_two
#print axioms weight_two
#print axioms rigid
end Single
