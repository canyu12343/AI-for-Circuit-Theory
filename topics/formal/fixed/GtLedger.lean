import GtWiring

namespace Fixed.Tri.Sweep.Ledger
variable {m w l r : Nat} {v : Int} {N : Net} {a : Port}

theorem named (h : N.Hits m v) :
    ∃ u∈unit::ports m, v=read N u := by
  have use (t : Tag) (i) (hi : i<count m t) :=
    List.mem_cons_of_mem unit ((activity (a:=(t,i)) (m:=m)).mpr hi)
  rcases h with rfl|rfl|⟨a,ha,rfl⟩|⟨t,ht,q⟩|⟨i,hi,q⟩|⟨j,hj,q⟩
  · exact ⟨unit,List.mem_cons_self,rfl⟩
  · exact ⟨_,use .common 0 (Nat.lt_succ_self _),rfl⟩
  · exact ⟨_,use .seed a ha,rfl⟩
  · rcases q with q|q|q|q|q|q
    · exact ⟨_,use .f t ht,q⟩
    · exact ⟨_,use .g t ht,q⟩
    · exact ⟨_,use .k t ht,q⟩
    · exact ⟨_,use .lo t ht,q⟩
    · exact ⟨_,use .hi t ht,q⟩
    exact ⟨_,use .pad t ht,q⟩
  · rcases q with q|q|q|q
    · exact ⟨_,use .y i hi,q⟩
    · exact ⟨_,use .x i hi,q⟩
    · exact ⟨_,use .pair i hi,q⟩
    exact ⟨_,use .lock i hi,q⟩
  rcases q with q|q|q
  · exact ⟨_,use .left j hj,q⟩
  · exact ⟨_,use .right j hj,q⟩
  exact ⟨_,use .result j hj,q⟩

theorem listed (N : Net) (ha : a∈unit::ports m) : N.Hits m (read N a) := by
  rcases List.mem_cons.mp ha with rfl|h
  · exact .inl rfl
  obtain ⟨t,i⟩:=a
  have e := activity.mp h
  cases t <;> simp only [count] at e
  · exact (Nat.not_lt_zero _ e).elim
  · exact .inr (.inr (.inl ⟨_,e,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_,e,.inl rfl⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_,e,.inr (.inl rfl)⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_,e,.inr (.inr (.inl rfl))⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,e,.inl rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,e,.inr (.inl rfl)⟩))))
  · exact .inr (.inr (.inr (.inl ⟨_,e,.inr (.inr (.inr (.inl rfl)))⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_,e,.inr (.inr (.inr (.inr (.inl rfl))))⟩)))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,e,.inr (.inr (.inl rfl))⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,e,.inl rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨_,e,.inr (.inl rfl)⟩))))
  · exact .inr (.inr (.inr (.inl ⟨_,e,.inr (.inr (.inr (.inr (.inr rfl))))⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_,e,.inr (.inr (.inr rfl))⟩))))
  exact .inr (.inr (.inr (.inr (.inr ⟨_,e,.inr (.inr rfl)⟩))))

/-- Finite DAG with its fixed predecessor pairs. No placement of the
    distinct requested outputs is specified. -/
def Works (m w l r : Nat) : Prop :=
  ∃ A : Port → Int, A unit=1 ∧ Board (Syntax l r) A m ∧
    (∀ v∈requests m, ∃ a∈unit::ports m,v=A a) ∧
    (∀ a∈unit::ports m,(A a).natAbs<2^w)

theorem same : Works m w l r ↔ Feasible m w l r := by
  constructor
  · rintro ⟨A,u,g,h,b⟩
    refine ⟨unpack A,of_board u g,req_covered.mpr ?_,?_⟩
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := h v hv
      rw [←round u ha]
      exact listed _ ha
    intro v hv
    obtain ⟨a,ha,rfl⟩ := named hv
    rw [round u ha]
    exact b _ ha
  rintro ⟨N,g,h,b⟩
  exact ⟨read N,rfl,on_board g,fun v hv => named (req_covered.mp h v hv),
    fun a ha => b _ (listed _ ha)⟩

theorem exact_dag : Works m w l r ↔ Budget m w l r := same.trans exact_all

#print axioms exact_dag
end Fixed.Tri.Sweep.Ledger
