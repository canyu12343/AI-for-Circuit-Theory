import DtEnvelope

namespace Fixed.Two

/-- Attainment of the charging envelope by a list of requests. This
    does not assert attainment of a hardware width lower bound. -/
def rank (w j : Nat) := w-(j+1)/2

def ranked (w j : Nat) : Int :=
  if j%2=0 then 2^(rank w j)-1 else 2^(rank w j)+1

def ranks (w k : Nat) := (List.range k).map (ranked w)

variable {w j k : Nat}

theorem ranked_binary (w j : Nat) : Binary (ranked w j) (rank w j) := by
  unfold ranked Binary
  split <;> omega

theorem ranked_bounds (h : j<2*w-3) : 2≤rank w j ∧ rank w j≤w := by
  unfold rank
  omega

private theorem at_least_four (h : 2≤j) : (4:Int)≤2^j := monotone h

theorem ranked_ask (h : j<2*w-3) : Ask w (ranked w j) := by
  obtain ⟨lo,hi⟩ := ranked_bounds h
  have a := at_least_four lo
  have b : (2:Int)∣2^rank w j := by simpa using Build.even_shift 1 (rank w j) (by omega)
  have c := monotone hi
  unfold ranked
  split
  · exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
  rename_i m
  have := twice (i:=rank w j) (j:=w) (by unfold rank;omega)
  exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

theorem ranked_q (h : j<2*w-3) : q w (ranked w j)=rank w j := by
  obtain ⟨lo,hi⟩ := ranked_bounds h
  have e := ranked_binary w j
  have low := q_max e hi
  by_cases z : rank w j<q w (ranked w j)
  · have f := q_binary (show 0<q w (ranked w j) by omega)
    have := twice z
    have := at_least_four lo
    unfold Binary at e f
    omega
  omega

theorem ranked_ticket (h : j<2*w-3) : ticket w (ranked w j)=j := by
  unfold ticket
  rw [ranked_q h]
  by_cases m : j%2=0
  · rw [ite_eq_left (show ranked w j=2^(rank w j)-1 from ite_eq_left m)]
    unfold rank
    omega
  have e : ranked w j=2^(rank w j)+1 := ite_eq_right m
  rw [ite_eq_right (show ranked w j≠2^(rank w j)-1 by omega)]
  unfold rank
  omega

theorem ranks_clean (h : k≤2*w-3) : (ranks w k).Nodup := by
  refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem ?_)
  intro i j a b ne eq
  have p := ranked_ticket (w:=w) (Nat.lt_of_lt_of_le (List.mem_range.mp a) h)
  have q := ranked_ticket (w:=w) (Nat.lt_of_lt_of_le (List.mem_range.mp b) h)
  exact ne (p.symm.trans ((congrArg (ticket w) eq).trans q))

theorem ranks_bill (h : k≤2*w-3) : charge w (ranks w k)+loss k=k*w := by
  induction k with
  | zero => simp [charge,ranks,loss]
  | succ k ih =>
    have p := ih (by omega)
    have b := ranked_q (w:=w) (j:=k) h
    have e : charge w (ranks w (k+1))=charge w (ranks w k)+rank w k := by
      simp [charge,ranks,List.range_succ,b]
    rw [e,loss_succ,Nat.succ_mul]
    unfold rank
    omega

theorem exact_charge (w k : Nat) :
    ∃ ts, ts.Nodup ∧ ts.length≤k ∧ (∀ t∈ts, Ask w t) ∧ charge w ts=envelope w k := by
  let n := min k (2*w-3)
  have h : n≤2*w-3 := Nat.min_le_right _ _
  refine ⟨ranks w n,ranks_clean h,?_,?_,?_⟩
  · simp only [ranks,List.length_map,List.length_range]
    exact Nat.min_le_left _ _
  · intro t m
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    exact ranked_ask (Nat.lt_of_lt_of_le (List.mem_range.mp mj) h)
  have e := ranks_bill h
  change charge w (ranks w n)=n*w-loss n
  omega

#print axioms exact_charge
end Fixed.Two
