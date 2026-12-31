import BwWord

/- All output bits at a larger spacing are either rewired old bits
   or a borrow flag. For a signed input the only non-free flag can be
   recovered from one old bit and the input's low bit, by one XOR. -/
namespace SpacedBits
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000
variable {d M i j k N R : Nat} {c x z : Int} {a : Carry} {p : Word}

def flag (a : Carry) : Wire := fun x => a.val x%2
def raw (i : Nat) : Wire := fun x => bit x i
def negative (p : Word) := ∃ c∈p, c<0

theorem head_tail (bound : height (c::p) M) : c.natAbs≤M ∧ height p M :=
  ⟨bound c List.mem_cons_self,fun z hz=>bound z (List.mem_cons_of_mem _ hz)⟩

/-- Dense coefficient lists, including internal zeroes. A single index
    map works for all input values simultaneously. -/
theorem replicate (bound : height p M) (wide : cut d M≤N) (other : cut d M≤R)
    (align : N≤R ∨ cut d M<R) (a : Carry) (i : Nat) :
    ∃ j,same d (output a p N i) (output a p R j) := by
  induction p generalizing a i with
  | nil => exact ⟨i,fun x _=>by simp [output,eval]⟩
  | cons c p ih =>
    obtain ⟨hc,hp⟩:=head_tail bound
    by_cases lo : i<N
    · by_cases l : i<R
      · exact ⟨i,fun x _=>by rw [low a p lo,low a p l]⟩
      refine ⟨cut d M,?_⟩
      intro x t
      rw [low a p lo,low a p (show cut d M<R by omega),
        bit_sign hc t a (by omega : cut d M≤i),bit_sign hc t a (Nat.le_refl _)]
    obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le (show N≤i by omega)
    obtain ⟨z,hz⟩:=ih hp (advance a c) j
    refine ⟨R+z,?_⟩
    intro x t
    rw [e,high hc t a p wide,high hc t a p other]
    exact hz _ t

theorem no_negative (h : advance a c=.pos) : a=.pos ∨ c<0 := by
  unfold advance at h
  split at h
  · contradiction
  split at h <;> simp_all

theorem expand (bound : height p M) (wide : cut d M≤N) (other : cut d M≤R)
    (a : Carry) (i : Nat) :
    (∃ j,same d (output a p N i) (output a p R j)) ∨
    ∃ b, (b=Carry.pos → negative p ∨ a=.pos) ∧ same d (output a p N i) (flag b) := by
  induction p generalizing a i with
  | nil => exact .inl ⟨i,fun x _=>by simp [output,eval]⟩
  | cons c p ih =>
    obtain ⟨hc,hp⟩:=head_tail bound
    have enlarge : negative p ∨ advance a c=.pos → negative (c::p) ∨ a=.pos := by
      rintro (⟨y,hy,lt⟩|e)
      · exact .inl ⟨y,List.mem_cons_of_mem _ hy,lt⟩
      rcases no_negative e with yes|neg
      · exact .inr yes
      exact .inl ⟨c,List.mem_cons_self,neg⟩
    by_cases lo : i<N
    · by_cases l : i<R
      · exact .inl ⟨i,fun x _=>by rw [low a p lo,low a p l]⟩
      refine .inr ⟨advance a c,fun h=>enlarge (.inr h),?_⟩
      intro x t
      rw [low a p lo]
      exact bit_sign hc t a (by omega)
    obtain ⟨j,e⟩:=Nat.exists_eq_add_of_le (show N≤i by omega)
    rcases ih hp (advance a c) j with ⟨z,hz⟩|⟨b,yes,hz⟩
    · refine .inl ⟨R+z,?_⟩
      intro x t
      rw [e,high hc t a p wide,high hc t a p other]
      exact hz _ t
    refine .inr ⟨b,fun h=>enlarge (yes h),?_⟩
    intro x t
    rw [e,high hc t a p wide]
    exact hz _ t

def recover (c : Int) (z x : Int) := (z+c%2*x)%2

theorem parity (a : Carry) (p : Word) (N : Nat) (pos : 0<N) :
    ∃ c,∀ x, recover c (output a p N 0 x) (raw 0 x) = flag a x := by
  cases p with
  | nil =>
    refine ⟨0,fun x=>?_⟩
    simp [recover,output,eval,bit,flag]
  | cons c p =>
    refine ⟨c,fun x=>?_⟩
    rw [low a p pos]
    unfold raw bit recover flag
    simp only [Int.pow_zero,Int.ediv_one]
    rw [Int.add_emod (c*x),Int.mul_emod]
    have z := Int.emod_nonneg c (by decide : (2:Int)≠0)
    have h := Int.emod_lt_of_pos c (by decide : (0:Int)<2)
    rcases (by omega : c%2=0 ∨ c%2=1) with e|e <;> rw [e] <;> simp <;> omega

theorem recovery_input (bound : height p M) (wide : cut d M≤N)
    (neg : negative p) (a : Carry) :
    ∃ i c,∀ x, fits d x → recover c (output a p N i x) (raw 0 x)=flag .pos x := by
  induction p generalizing a with
  | nil => simp [negative] at neg
  | cons c p ih =>
    obtain ⟨hc,hp⟩:=head_tail bound
    by_cases e:c<0
    · obtain ⟨z,h⟩:=parity .pos p N (by unfold cut at wide;omega)
      refine ⟨N+0,z,?_⟩
      intro x t
      rw [high hc t a p wide,show advance a c=.pos by simp [advance,e,show ¬0<c by omega]]
      exact h _
    have tail : negative p := by
      obtain ⟨z,m,u⟩:=neg
      exact ⟨z,(List.mem_cons.mp m).resolve_left (by intro eq;subst z;omega),u⟩
    obtain ⟨j,z,h⟩:=ih hp tail (advance a c)
    refine ⟨N+j,z,?_⟩
    intro x t
    rw [high hc t a p wide]
    exact h _ t

#print axioms replicate
#print axioms expand
#print axioms recovery_input
end SpacedBits
