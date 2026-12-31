import SuDepthClass

/-!
Combine the distance classes without scheduling their output sum yet.
Global charge is one per lower copy, plus at most d+1 attachments per
positive distance, with no charge for empty distance classes.
-/
namespace Shift.Positive

private theorem collect {cap b m n : Nat} {a : Plan} {l r s : List Entry}
    (perm : (r++s).Perm l) (dist : (l.map Entry.pos).Nodup)
    (first : Out cap b a r m) (next : ∀ c, Timed cap c → a ⊆ c → Out cap b c s n) :
    Out cap b a l (m+n) := by
  obtain ⟨c,x,hc,ac,px,bx,dx,sx,vx,rx⟩ := first
  obtain ⟨f,y,hf,cf,py,by',dy,sy,vy,ry⟩ := next c hc ac
  have nd := (perm.map Entry.pos).symm.nodup dist
  rw [List.map_append,List.nodup_append] at nd
  have sizes := perm.length_eq
  rw [List.length_append] at sizes
  refine ⟨f,x++y,hf,fun _ he => cf (ac he),?_,?_,?_,?_,?_,?_⟩
  · rw [List.length_append]; omega
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact (bx p h).mono cf
    · exact by' p h
  · rw [List.map_append,List.nodup_append]
    exact ⟨dx,dy,fun i hi j hj => nd.2.2 i (sx hi) j (sy hj)⟩
  · intro i hi
    apply (perm.map Entry.pos).mem_iff.mp
    rw [List.map_append] at hi ⊢
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun h => sx h) (fun h => sy h))
  · rw [cash_append,vx,vy,←total_append,total_perm _ perm]
  · rw [cash_append,← total_perm _ perm,total_append]
    omega

theorem grouped {cap b d : Nat} {a : Plan} {l : List Entry}
    (t : Nat) (hb : 0<b)
    (ok : Timed cap a) (tab : ReadyTable cap b a) (dig : Digits b l)
    (dist : (l.map Entry.pos).Nodup)
    (lim : total (Entry.value b) l ≤ cap) (size : total Entry.mass l ≤ 2^d)
    (tags : ∀ e ∈ l, e.tag ≤ t) : Out cap b a l (t*(d+1)) := by
  induction t generalizing l a with
  | zero =>
    rw [Nat.zero_mul]
    exact plain_packets ok tab dig dist lim (fun e he => Nat.eq_zero_of_le_zero (tags e he))
  | succ t ih =>
    let hit := fun e : Entry => decide (e.tag = t+1)
    let r := l.filter hit
    let s := l.filter (fun e => !hit e)
    have perm : (r++s).Perm l := List.filter_append_perm hit l
    have split := (perm.map Entry.pos).symm.nodup dist
    rw [List.map_append,List.nodup_append] at split
    have dr : Digits b r := fun e he => dig e (List.mem_filter.mp he).1
    have ds : Digits b s := fun e he => dig e (List.mem_filter.mp he).1
    have rt : ∀ e ∈ r, e.tag = t+1 := fun _ he => of_decide_eq_true (List.mem_filter.mp he).2
    have st : ∀ e ∈ s, e.tag ≤ t := by
      intro e he
      have mem := List.mem_filter.mp he
      have h := tags _ mem.1
      have hn : e.tag ≠ t+1 := by simpa only [hit,Bool.not_eq_true',decide_eq_false_iff_not] using mem.2
      omega
    rw [← total_perm _ perm,total_append] at lim size
    rw [Nat.succ_mul,Nat.add_comm (t*(d+1))]
    exact collect perm dist
      (class_packets (d:=d) hb (Nat.zero_lt_succ t) ok tab dr split.1 (by omega) rt (by omega))
      (fun _ h hh => ih h (tab.mono hh) ds split.2.1 (by omega) (by omega) st)

end Shift.Positive
