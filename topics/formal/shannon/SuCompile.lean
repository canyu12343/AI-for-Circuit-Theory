import SuWire

/-!
Count a nonempty plain class by one fewer gate than its length. A positive
tag adds one duplication gate. Merging the nonempty classes adds one fewer
gate than their number. A shared table remains available throughout.
-/
namespace Shift.Positive

def Made (cap b : Nat) (a : List Gate) (l : List Entry) (z extra : Nat) : Prop :=
  ∃ c : List Gate, Legal cap c ∧ Extend a c ∧ c.length+1 ≤ a.length+l.length+extra ∧
    Wire b l c z

private theorem plains {cap b : Nat} {l : List Entry} {a : List Gate}
    (ok : Legal cap a) (tab : Table cap b a) (dig : Digits b l)
    (dist : (l.map Entry.pos).Nodup)
    (ne : l ≠ []) (lim : total (Entry.low b) l ≤ cap) :
    Made cap b a l (total (Entry.low b) l) 0 := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rw [total_cons] at lim ⊢
    have leaf : Wire b [e] a (Entry.low b e) :=
      Wire.digit tab (dig e (List.mem_cons_self ..)) (by omega)
    by_cases hnil : l = []
    · subst l
      exact ⟨a,ok,Extend.refl _,by simp,by simpa using leaf⟩
    rw [List.map_cons,List.nodup_cons] at dist
    obtain ⟨c,okc,sub,len,w⟩ := ih (fun u h => dig u (List.mem_cons_of_mem _ h))
      dist.2 hnil (by omega)
    have sep : ∀ i ∈ [e].map Entry.pos, ∀ j ∈ l.map Entry.pos, i ≠ j := by
      intro i hi j hj eq
      have eq' : i = e.pos := by simpa using hi
      rw [← eq,eq'] at hj
      exact dist.1 hj
    obtain ⟨g,hg,hw⟩ := Wire.add okc (leaf.extend sub) w sep lim
    exact ⟨g::c,hg,sub.trans (.cons _ _),by simp only [List.length_cons]; omega,hw⟩

private theorem uniformTag {cap b : Nat} {l : List Entry} {a : List Gate}
    (hb : 0 < b) (ok : Legal cap a) (tab : Table cap b a) (dig : Digits b l)
    (dist : (l.map Entry.pos).Nodup)
    (ne : l ≠ []) (lim : total (Entry.value b) l ≤ cap)
    (t : Nat) (ht : ∀ e ∈ l, e.tag = t) :
    Made cap b a l (total (Entry.value b) l) (if t = 0 then 0 else 1) := by
  rw [total_tag b ht] at lim ⊢
  by_cases ht' : t = 0
  · simp only [repeatAt,ht',ite_true] at lim ⊢
    exact plains ok tab dig dist ne lim
  simp only [repeatAt,ht',ite_false] at lim ⊢
  obtain ⟨c,okc,sub,len,w⟩ := plains ok tab dig dist ne (by omega)
  obtain ⟨g,hg,hw⟩ := Wire.double okc w (Nat.mul_pos hb (Nat.pos_of_ne_zero ht')) lim
  exact ⟨g::c,hg,sub.trans (.cons _ _),by simp only [List.length_cons]; omega,hw⟩

private theorem reindex {cap b : Nat} {a : List Gate} {l r : List Entry} {i j : Nat}
    (perm : r.Perm l) (le : i ≤ j)
    (made : Made cap b a r (total (Entry.value b) r) i) :
    Made cap b a l (total (Entry.value b) l) j := by
  obtain ⟨c,hc,sub,len,w⟩ := made
  have sizes := perm.length_eq
  rw [total_perm _ perm] at w
  exact ⟨c,hc,sub,by omega,w.restrict (fun _ he => (perm.map Entry.pos).mem_iff.mp he)⟩

theorem compile {cap b : Nat} (t : Nat) (hb : 0 < b)
    {l : List Entry} {a : List Gate}
    (ok : Legal cap a) (tab : Table cap b a) (dig : Digits b l)
    (dist : (l.map Entry.pos).Nodup)
    (ne : l ≠ []) (lim : total (Entry.value b) l ≤ cap)
    (tags : ∀ e ∈ l, e.tag ≤ t) :
    Made cap b a l (total (Entry.value b) l) t := by
  induction t generalizing l a with
  | zero =>
    exact uniformTag hb ok tab dig dist ne lim 0 (fun e he => Nat.eq_zero_of_le_zero (tags e he))
  | succ t ih =>
    let hit := fun e : Entry => decide (e.tag = t+1)
    let r := l.filter hit
    let s := l.filter (fun e => !hit e)
    have perm : (r++s).Perm l := List.filter_append_perm hit l
    have split := List.nodup_append.mp (by
      rw [← List.map_append]
      exact (perm.map Entry.pos).symm.nodup dist : (r.map Entry.pos ++ s.map Entry.pos).Nodup)
    have dr : Digits b r := fun e he => dig e (List.mem_filter.mp he).1
    have ds : Digits b s := fun e he => dig e (List.mem_filter.mp he).1
    have rt : ∀ e ∈ r, e.tag = t+1 := fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
    have st : ∀ e ∈ s, e.tag ≤ t := by
      intro e he
      have mem := List.mem_filter.mp he
      have h := tags _ mem.1
      have hn : e.tag ≠ t+1 := by simpa only [hit,Bool.not_eq_true',decide_eq_false_iff_not] using mem.2
      omega
    have sum : total (Entry.value b) r + total (Entry.value b) s ≤ cap := by
      rw [← total_append,total_perm _ perm]
      exact lim
    by_cases emptyR : r = []
    · have p : s.Perm l := by simpa [emptyR] using perm
      have ns : s ≠ [] := by
        intro eq
        apply ne
        simpa [eq] using p.symm
      exact reindex p (Nat.le_succ t) (ih ok tab ds split.2.1 ns (by omega) st)
    obtain ⟨c,okc,ac,len,w⟩ := uniformTag hb ok tab dr split.1 emptyR (by omega) (t+1) rt
    by_cases emptyS : s = []
    · have p : r.Perm l := by simpa [emptyS] using perm
      exact reindex (i:=1) p (by omega) ⟨c,okc,ac,len,w⟩
    obtain ⟨d,okd,cd,len',w'⟩ := ih okc (tab.mono ac) ds split.2.1 emptyS (by omega) st
    obtain ⟨g,hg,hw⟩ := Wire.add okd (w.extend cd) w' split.2.2 sum
    apply reindex perm (Nat.le_refl _)
    rw [total_append]
    refine ⟨g::d,hg,ac.trans (cd.trans (.cons _ _)),?_,hw⟩
    simp only [List.length_cons,List.length_append]
    have k : c.length+1 ≤ a.length+r.length+1 := len
    omega

end Shift.Positive
